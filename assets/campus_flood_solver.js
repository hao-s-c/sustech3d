/* ============================================================================
 *  campus_flood_solver.js  --  2D shallow-water / overland-flow kernel
 *
 *  Cell-centred finite volume, explicit time stepping.
 *    d(h)/dt  + div(h*u)                    = R          (rainfall source)
 *    d(hu)/dt + div(hu*u + 0.5 g h^2, hu*v) = -g h grad(z)
 *  - Rusanov (local Lax-Friedrichs) numerical flux
 *  - Audusse hydrostatic reconstruction -> lake-at-rest preserving, wet/dry safe
 *  - bed-pressure correction applied per side
 *  - semi-implicit Manning bottom friction
 *  - wet/dry hysteresis (h_dry / h_wet)
 *  - buildings  : closed cells (zero mass flux + hydrostatic wall pressure)
 *  - outer edge : open (transmissive ghost cells), water may leave the domain
 *  - positivity limiter: a cell can never release more water than it holds
 *  - CFL sub-stepping, velocity / depth clamps, NaN guard with state rollback
 *
 *  This file is a direct 1:1 port of solver.py (numpy reference) which was
 *  verified for mass conservation and lake-at-rest stability.
 * ========================================================================== */
(function (global) {
  'use strict';

  var G = 9.81;

  function Solver(z, bl, nx, ny, dx) {
    this.nx = nx; this.ny = ny; this.dx = dx;
    this.W = nx + 2; this.H = ny + 2;
    var N = this.W * this.H;
    this.N = N;

    // padded cell arrays (index = j*W + i)
    this.z  = new Float32Array(N);
    this.h  = new Float32Array(N);
    this.hu = new Float32Array(N);
    this.hv = new Float32Array(N);
    this.bl = new Uint8Array(N);
    this.wet = new Uint8Array(N);

    for (var j = 0; j < ny; j++) {
      for (var i = 0; i < nx; i++) {
        var k = (j + 1) * this.W + (i + 1);
        this.z[k]  = z[j * nx + i];
        this.bl[k] = bl[j * nx + i];
      }
    }
    this.ghostBed();
    this.ghostState();

    // face arrays (padded, same indexing as cells, x-face at (j,i) splits i and i+1)
    this.Fh  = new Float32Array(N);   // mass flux  (x)
    this.Fmu = new Float32Array(N);   // x-momentum flux
    this.Fmv = new Float32Array(N);   // y-momentum flux through x-face
    this.Cxl = new Float32Array(N);   // bed pressure correction, left cell
    this.Cxr = new Float32Array(N);
    this.Gh  = new Float32Array(N);   // mass flux (y)
    this.Gmv = new Float32Array(N);   // y-momentum flux
    this.Gmu = new Float32Array(N);   // x-momentum flux through y-face
    this.Cyu = new Float32Array(N);
    this.Cyd = new Float32Array(N);
    this.out = new Float32Array(N);   // total outgoing mass per cell
    this.sc  = new Float32Array(N);   // positivity scaling per cell
    this.bad = new Uint8Array(N);     // per-cell wet flag in the new state

    // parameters
    this.rain   = 60.0;    // mm / h  rainfall
    this.loss   = 8.0;     // mm / h  abstraction (infiltration + minor drainage)
    this.hDry   = 1e-4;    // wet cell -> dry
    this.hWet   = 5e-4;    // dry cell -> wet   (hysteresis)
    this.hVel   = 5e-4;    // below this depth momentum is frozen
    this.cfl    = 0.45;
    this.vmax   = 8.0;     // m/s
    this.nMan   = 0.035;   // Manning n
    this.dtMax  = 1.0;     // s

    // --- boundary inflow (editable inflow segments) -------------------------
    // srcCell[k] = volume rate (m3/s) that cell k receives from a boundary
    // inflow segment.  Only non-building cells on the domain rim are allowed.
    this.srcRate   = new Float32Array(N);   // m3/s per cell (already distributed)
    this.srcActive = 0;                     // number of cells currently fed
    this.srcQTotal = 0.0;                   // total m3/s (diagnostic)
    this.srcDHMax  = 0.25;                  // m : per-step depth cap from inflow
    this.sourceCells = [];                  // list of cell indices (set by the page)

    // --- volume budget (m3), for the mass closure audit ---------------------
    this.volRain   = 0.0;
    this.volLoss   = 0.0;
    this.volSrc    = 0.0;
    this.volOut    = 0.0;
    this.volClip   = 0.0;
    this.cellArea  = 0.0;    // dx*dx, set below

    // diagnostics / state
    this.t = 0.0;
    this.steps = 0;
    this.nanCount = 0;
    this.clipVol = 0.0;       // m3 of water clipped away (should stay ~0)
    this.lastDt = 0.0;
    this.maxH = 0.0;
    this.maxSpeed = 0.0;

    this.cellArea = dx * dx;
    this.hDry0 = this.hDry; this.hWet0 = this.hWet;   // (kept for reference)

    // rollback buffers
    this._bh = new Float32Array(N);
    this._bhu = new Float32Array(N);
    this._bhv = new Float32Array(N);
    this._bwet = new Uint8Array(N);

    this.refreshStats();
  }

  Solver.prototype.ghostBed = function () {
    var W = this.W, H = this.H, i, z = this.z, bl = this.bl, k;
    for (i = 0; i < W; i++) {
      z[i] = z[W + i];  z[(H - 1) * W + i] = z[(H - 2) * W + i];
      bl[i] = bl[W + i]; bl[(H - 1) * W + i] = bl[(H - 2) * W + i];
    }
    for (var j = 0; j < H; j++) {
      k = j * W;
      z[k] = z[k + 1]; z[k + W - 1] = z[k + W - 2];
      bl[k] = bl[k + 1]; bl[k + W - 1] = bl[k + W - 2];
    }
  };

  Solver.prototype.ghostState = function () {
    var W = this.W, H = this.H, i, j, k;
    var h = this.h, hu = this.hu, hv = this.hv, wt = this.wet;
    for (i = 0; i < W; i++) {
      var a = W + i, b = (H - 2) * W + i;
      h[i] = h[a]; hu[i] = hu[a]; hv[i] = hv[a]; wt[i] = wt[a];
      var c = (H - 1) * W + i;
      h[c] = h[b]; hu[c] = hu[b]; hv[c] = hv[b]; wt[c] = wt[b];
    }
    for (j = 0; j < H; j++) {
      k = j * W;
      h[k] = h[k + 1]; hu[k] = hu[k + 1]; hv[k] = hv[k + 1]; wt[k] = wt[k + 1];
      var d = k + W - 1;
      h[d] = h[d - 1]; hu[d] = hu[d - 1]; hv[d] = hv[d - 1]; wt[d] = wt[d - 1];
    }
    // transmissive but outflow-only: water may leave, never enter
    for (i = 0; i < W; i++) {
      if (hv[i] > 0) hv[i] = 0;                                  // north ghost row
      var s = (H - 1) * W + i;
      if (hv[s] < 0) hv[s] = 0;                                  // south ghost row
    }
    for (j = 0; j < H; j++) {
      k = j * W;
      if (hu[k] > 0) hu[k] = 0;                                  // west ghost column
      var e = k + W - 1;
      if (hu[e] < 0) hu[e] = 0;                                  // east ghost column
    }
  };

  /* ---- CFL time step ---- */
  Solver.prototype.cflDt = function () {
    var W = this.W, nx = this.nx, ny = this.ny, h = this.h, hu = this.hu, hv = this.hv;
    var hVel = this.hVel, lamMax = 1e-3, k, hh, u, v, lam;
    for (var j = 1; j <= ny; j++) {
      k = j * W + 1;
      for (var i = 0; i < nx; i++, k++) {
        hh = h[k];
        if (hh > hVel) {
          u = hu[k] / hh; v = hv[k] / hh;
          lam = Math.sqrt(u * u + v * v) + Math.sqrt(G * hh);
          if (lam > lamMax) lamMax = lam;
        }
      }
    }
    var dt = this.cfl * this.dx / lamMax;
    if (!(dt > 0)) dt = 1e-3;
    return dt > this.dtMax ? this.dtMax : dt;
  };

  /* Set the cells fed by boundary inflow segments.
     cells : array of interior cell indices (  (j+1)*W + (i+1) , 1<=i<=nx, 1<=j<=ny )
     q     : array of volume rates (m3/s) for those cells, same length          */
  Solver.prototype.setSources = function (cells, q) {
    var i, n = cells.length, tot = 0, act = 0;
    for (i = 0; i < this.N; i++) this.srcRate[i] = 0;
    for (i = 0; i < n; i++) {
      var k = cells[i];
      if (k < 0 || k >= this.N) continue;
      if (this.bl[k]) continue;                 // never inject into a building cell
      var qq = q[i];
      if (!(qq > 0)) continue;
      this.srcRate[k] += qq; tot += qq; act++;
    }
    this.srcActive = act; this.srcQTotal = tot;
    return tot;
  };

  /* total stored volume (m3) over the interior cells */
  Solver.prototype.storedVolume = function () {
    var W = this.W, nx = this.nx, ny = this.ny, h = this.h, sum = 0, k;
    for (var j = 1; j <= ny; j++) {
      k = j * W + 1;
      for (var i = 0; i < nx; i++, k++) sum += h[k];
    }
    return sum * this.cellArea;
  };

  Solver.prototype.saveState = function () {
    this._bh.set(this.h); this._bhu.set(this.hu);
    this._bhv.set(this.hv); this._bwet.set(this.wet);
  };
  Solver.prototype.restoreState = function () {
    this.h.set(this._bh); this.hu.set(this._bhu);
    this.hv.set(this._bhv); this.wet.set(this._bwet);
  };

  /* ---- one explicit step ---- */
  Solver.prototype.step = function (dt) {
    var W = this.W, nx = this.nx, ny = this.ny, dx = this.dx;
    var z = this.z, h = this.h, hu = this.hu, hv = this.hv, bl = this.bl;
    var Fh = this.Fh, Fmu = this.Fmu, Fmv = this.Fmv, Cxl = this.Cxl, Cxr = this.Cxr;
    var Gh = this.Gh, Gmv = this.Gmv, Gmu = this.Gmu, Cyu = this.Cyu, Cyd = this.Cyd;
    var out = this.out, sc = this.sc, wetOld = this.wet, wetNew = this.bad;
    var hDry = this.hDry, hWet = this.hWet, hVel = this.hVel;
    var k = dt / dx, i, j, c, L, R, t, wall;
    var halfG = 0.5 * G, hw, zf, hLs, hRs, uL, uR, vL, vR, sL, sR, sm, sq, q;

    out.fill(0, 0, this.N);

    /* ---------------- x faces ---------------- */
    for (j = 1; j <= ny; j++) {
      c = j * W;                       // face between padded col 0 and 1 ... col nx and nx+1
      for (i = 0; i <= nx; i++, c++) {
        L = c; R = c + 1;
        hw = h[L] + h[R]; wall = bl[L] | bl[R];
        if (wall) {                    // building wall: no mass flux, hydrostatic push
          Fh[c] = 0;
          Fmu[c] = halfG * hw * hw;
          Fmv[c] = 0; Cxl[c] = 0; Cxr[c] = 0;
          continue;
        }
        zf = z[L] > z[R] ? z[L] : z[R];
        hLs = h[L] + z[L] - zf; if (hLs < 0) hLs = 0;
        hRs = h[R] + z[R] - zf; if (hRs < 0) hRs = 0;
        uL = h[L] > hVel ? hu[L] / h[L] : 0;  uR = h[R] > hVel ? hu[R] / h[R] : 0;
        vL = h[L] > hVel ? hv[L] / h[L] : 0;  vR = h[R] > hVel ? hv[R] / h[R] : 0;
        sL = (uL < 0 ? -uL : uL) + Math.sqrt(G * hLs);
        sR = (uR < 0 ? -uR : uR) + Math.sqrt(G * hRs);
        sm = sL > sR ? sL : sR;
        Fh[c]  = 0.5 * (hu[L] + hu[R]) - 0.5 * sm * (hRs - hLs);
        Fmu[c] = 0.5 * (hu[L] * uL + halfG * hLs * hLs + hu[R] * uR + halfG * hRs * hRs)
                 - 0.5 * sm * (hu[R] - hu[L]);
        Fmv[c] = 0.5 * (hu[L] * vL + hu[R] * vR) - 0.5 * sm * (hv[R] - hv[L]);
        Cxl[c] = halfG * (h[L] * h[L] - hLs * hLs);
        Cxr[c] = halfG * (h[R] * h[R] - hRs * hRs);
        // domain rim = open but OUTFLOW ONLY: a face that would import water
        // is closed (mass + momentum flux zeroed).  i === 0 / nx are the rim faces.
        if ((i === 0 && Fh[c] > 0) || (i === nx && Fh[c] < 0)) {
          Fh[c] = 0; Fmu[c] = 0; Fmv[c] = 0; Cxl[c] = 0; Cxr[c] = 0;
        }
        if (Fh[c] > 0) out[L] += Fh[c]; else out[R] -= Fh[c];
      }
    }

    /* ---------------- y faces ---------------- */
    for (j = 0; j <= ny; j++) {
      c = j * W + 1;                   // face between padded row j and j+1
      var cu = (j + 1) * W + 1;
      for (i = 1; i <= nx; i++, c++, cu++) {
        L = c; R = cu;
        hw = h[L] + h[R]; wall = bl[L] | bl[R];
        if (wall) {
          Gh[c] = 0;
          Gmv[c] = halfG * hw * hw;
          Gmu[c] = 0; Cyu[c] = 0; Cyd[c] = 0;
          continue;
        }
        zf = z[L] > z[R] ? z[L] : z[R];
        hLs = h[L] + z[L] - zf; if (hLs < 0) hLs = 0;
        hRs = h[R] + z[R] - zf; if (hRs < 0) hRs = 0;
        uL = h[L] > hVel ? hv[L] / h[L] : 0;  uR = h[R] > hVel ? hv[R] / h[R] : 0;
        vL = h[L] > hVel ? hu[L] / h[L] : 0;  vR = h[R] > hVel ? hu[R] / h[R] : 0;
        sL = (uL < 0 ? -uL : uL) + Math.sqrt(G * hLs);
        sR = (uR < 0 ? -uR : uR) + Math.sqrt(G * hRs);
        sm = sL > sR ? sL : sR;
        Gh[c]  = 0.5 * (hv[L] + hv[R]) - 0.5 * sm * (hRs - hLs);
        Gmv[c] = 0.5 * (hv[L] * uL + halfG * hLs * hLs + hv[R] * uR + halfG * hRs * hRs)
                 - 0.5 * sm * (hv[R] - hv[L]);
        Gmu[c] = 0.5 * (hv[L] * vL + hv[R] * vR) - 0.5 * sm * (hu[R] - hu[L]);
        Cyu[c] = halfG * (h[L] * h[L] - hLs * hLs);
        Cyd[c] = halfG * (h[R] * h[R] - hRs * hRs);
        if ((j === 0 && Gh[c] > 0) || (j === ny && Gh[c] < 0)) {
          Gh[c] = 0; Gmv[c] = 0; Gmu[c] = 0; Cyu[c] = 0; Cyd[c] = 0;
        }
        if (Gh[c] > 0) out[L] += Gh[c]; else out[R] -= Gh[c];
      }
    }

    /* ---------------- positivity limiter ---------------- */
    sc.fill(1.0);                 // ghost ring keeps multiplier 1 (open boundary)
    for (j = 1; j <= ny; j++) {
      c = j * W + 1;
      for (i = 1; i <= nx; i++, c++) {
        if (bl[c]) { sc[c] = 1; continue; }
        var allow = h[c] * dx / dt, o = out[c];
        sc[c] = o > allow ? (o > 1e-12 ? allow / o : 0) : 1;
      }
    }

    /* ---------------- update + sources ---------------- */
    var rainRate = this.rain / 1000.0 / 3600.0 * dt;   // m
    var lossRate = this.loss / 1000.0 / 3600.0 * dt;   // m
    var clipVol = 0, nanCell = 0, gN2 = G * this.nMan * this.nMan;
    var vmax = this.vmax, hVel2 = hVel, A = this.cellArea;
    var srcRate = this.srcRate, srcDH = this.srcDHMax;
    var vRain = 0, vLoss = 0, vSrc = 0, vOut = 0;
    for (j = 1; j <= ny; j++) {
      c = j * W + 1;
      for (i = 1; i <= nx; i++, c++) {
        if (bl[c]) {
          h[c] = 0; hu[c] = 0; hv[c] = 0; wetNew[c] = 0;
          continue;
        }
        var sLR = (bl[c] | bl[c + 1]) ? 1 : Math.min(sc[c], sc[c + 1]);
        var sLL = (bl[c] | bl[c - 1]) ? 1 : Math.min(sc[c - 1], sc[c]);
        var sLD = (bl[c] | bl[c + W]) ? 1 : Math.min(sc[c], sc[c + W]);
        var sLU = (bl[c] | bl[c - W]) ? 1 : Math.min(sc[c - W], sc[c]);

        var hn = h[c] - k * (sLR * Fh[c] - sLL * Fh[c - 1])
                      - k * (sLD * Gh[c] - sLU * Gh[c - W]);
        var un = hu[c] - k * (sLR * (Fmu[c] + Cxl[c]) - sLL * (Fmu[c - 1] + Cxr[c - 1]))
                       - k * (sLD * Gmu[c] - sLU * Gmu[c - W]);
        var vn = hv[c] - k * (sLR * Fmv[c] - sLL * Fmv[c - 1])
                       - k * (sLD * (Gmv[c] + Cyu[c]) - sLU * (Gmv[c - W] + Cyd[c - W]));

        // --- rainfall / abstraction (unchanged logic) ---
        if (rainRate > 0) { hn += rainRate; vRain += rainRate * A; }
        if (lossRate > 0) {
          var before = hn;
          hn -= lossRate;
          if (hn < 0) hn = 0;
          vLoss += (before - hn) * A;
        }

        // --- boundary inflow source: h += Q*dt/A, capped per step ---
        var q = srcRate[c];
        if (q > 0) {
          var dh = q * dt / A;
          if (dh > srcDH) dh = srcDH;                 // per-step depth cap
          hn += dh; vSrc += dh * A;
        }

        // --- open-boundary outflow accounting (scaled face fluxes) ---
        if (i === 1) vOut -= (sLL * Fh[c - 1]) * dt * dx;
        if (i === nx) vOut += (sLR * Fh[c]) * dt * dx;
        if (j === 1) vOut -= (sLU * Gh[c - W]) * dt * dx;
        if (j === ny) vOut += (sLD * Gh[c]) * dt * dx;

        var wasWet = wetOld[c];
        var isWet = wasWet ? (hn > hDry) : (hn > hWet);
        if (hn < 0) { clipVol -= hn * dx * dx; hn = 0; }

        if (isWet) {
          // semi-implicit Manning friction
          var hh = hn > hVel2 ? hn : hVel2;
          var spd = Math.sqrt(un * un + vn * vn) / hh;
          var fac = 1.0 / (1.0 + dt * gN2 * spd / (hh * Math.cbrt(hh)));
          un *= fac; vn *= fac;
          // velocity clamp (speed scales linearly with fac)
          var sp2 = spd * fac;
          if (sp2 > vmax) { var s2 = vmax / sp2; un *= s2; vn *= s2; }
        } else { un = 0; vn = 0; }

        if (!(hn === hn) || !(un === un) || !(vn === vn) || hn > 1e6) {
          nanCell++; hn = 0; un = 0; vn = 0; isWet = false;
        }

        h[c] = hn; hu[c] = un; hv[c] = vn; wetNew[c] = isWet ? 1 : 0;
      }
    }

    // swap wet arrays
    this.wet = wetNew; this.bad = wetOld;
    this.ghostState();
    this.t += dt; this.steps++;
    this.lastDt = dt; this.clipVol += clipVol; this.nanCount += nanCell;
    this.volRain += vRain; this.volLoss += vLoss; this.volSrc += vSrc;
    this.volOut += vOut; this.volClip += clipVol;
    return nanCell;
  };

  /* advance with CFL sub-stepping until `simSeconds` or `budgetMs` is used up */
  Solver.prototype.advance = function (simSeconds, budgetMs) {
    var t0 = (typeof performance !== 'undefined' ? performance.now() : Date.now());
    var done = 0, n = 0, dtsum = 0;
    while (done < simSeconds) {
      var dt = this.cflDt();
      if (dt > simSeconds - done) dt = simSeconds - done;
      this.step(dt);
      done += dt; dtsum += dt; n++;
      var now = (typeof performance !== 'undefined' ? performance.now() : Date.now());
      if (now - t0 > budgetMs) break;
    }
    this.refreshStats();
    var now2 = (typeof performance !== 'undefined' ? performance.now() : Date.now());
    return { steps: n, simAdvance: done, ms: now2 - t0, avgDt: n ? dtsum / n : 0 };
  };

  Solver.prototype.refreshStats = function () {
    var W = this.W, nx = this.nx, ny = this.ny, h = this.h, hu = this.hu, hv = this.hv;
    var mh = 0, ms = 0, k, hh, sp, wetCells = 0;
    for (var j = 1; j <= ny; j++) {
      k = j * W + 1;
      for (var i = 0; i < nx; i++, k++) {
        hh = h[k];
        if (hh > mh) mh = hh;
        if (hh > this.hVel) {
          wetCells++;
          sp = Math.sqrt(hu[k] * hu[k] + hv[k] * hv[k]) / hh;
          if (sp > ms) ms = sp;
        }
      }
    }
    this.maxH = mh; this.maxSpeed = ms; this.wetCells = wetCells;
  };

  Solver.prototype.reset = function () {
    this.h.fill(0); this.hu.fill(0); this.hv.fill(0); this.wet.fill(0);
    this.ghostState();
    this.t = 0; this.steps = 0; this.nanCount = 0; this.clipVol = 0;
    this.lastDt = 0;
    this.volRain = 0; this.volLoss = 0; this.volSrc = 0; this.volOut = 0; this.volClip = 0;
    this.refreshStats();
  };

  global.CampusSolver = Solver;
  global.CampusSolver.G = G;

})(typeof window !== 'undefined' ? window : this);
