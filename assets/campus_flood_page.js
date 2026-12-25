/* ============================================================================
 *  campus_flood_page.js -- UI, 2D water-depth rendering, animation loop
 *  Standalone: no CDN, no external assets, works from file:// and http://
 * ========================================================================== */
(function () {
  'use strict';

  var $ = function (id) { return document.getElementById(id); };

  /* ---------------- URL parameters (before / after screenshots) ------------ */
  var P = {};
  (function () {
    var q = location.search.replace(/^\?/, '').split('&');
    for (var i = 0; i < q.length; i++) {
      var kv = q[i].split('=');
      if (kv[0]) P[decodeURIComponent(kv[0])] = decodeURIComponent(kv[1] || '');
    }
  })();
  function pnum(k, d) { var v = parseFloat(P[k]); return isFinite(v) ? v : d; }

  /* ---------------- state ---------------- */
  var canvas = $('flood'), ctx = canvas.getContext('2d', { alpha: false });
  var small = Math.min(window.innerWidth, screen.width || 9999) < 560 ||
              /Mobi|Android|iPhone|iPad/i.test(navigator.userAgent);

  var G = null;              // grid description
  var S = null;              // solver
  var nx, ny, W, dx;         // physical grid
  var vf, nvx, nvy, visDx;   // visual (render) grid
  var base = null, outImg = null, outd = null;
  var visMask = null, tmpRow = null, noise = null;
  var colOff = null, colW = null, rowJ0 = null, rowFy = null;
  var lutR, lutG, lutB, lutA, LUTN = 4096, LUT_HMAX = 1.2, LUT_INV = LUTN / 1.2;
  var lutMax = 1.2, lutMaxTarget = 1.2;   // adaptive depth scale
  var H_RENDER = 0.0012;     // depth below which nothing is drawn

  var playing = true;
  var dirty = true;
  var raf = 0;
  var modeFactor = 2;                    // 2 -> 10 m, 1 -> 5 m
  var simPerFrame = 2.0;                 // simulated seconds per animation frame
  var budgetMs = 20;                     // wall clock budget for the solver per frame
  var msPerStep = 0, lastSteps = 0;
  var fps = 0, fpsAcc = 0, fpsN = 0, fpsT = 0;
  var frameNo = 0;

  /* ---------------- colour ramp: pale blue -> deep blue ---------------- */
  var STOPS = [
    [0.00, 198, 231, 246, 62],
    [0.22, 150, 205, 236, 130],
    [0.48, 86, 165, 219, 180],
    [0.74, 30, 110, 190, 212],
    [1.00, 8, 45, 120, 236]
  ];
  function buildLut() {
    lutR = new Uint8Array(LUTN); lutG = new Uint8Array(LUTN);
    lutB = new Uint8Array(LUTN); lutA = new Uint8Array(LUTN);
    LUT_HMAX = lutMax;
    LUT_INV = LUTN / LUT_HMAX;
    var lmax = Math.log(1 + LUT_HMAX / 0.02);
    for (var i = 0; i < LUTN; i++) {
      var h = (i / LUTN) * LUT_HMAX;
      if (h < H_RENDER) { lutA[i] = 0; continue; }
      var t = Math.log(1 + h / 0.02) / lmax;          // log compression of depth
      if (t > 1) t = 1;
      var s = 0;
      while (s < STOPS.length - 2 && t > STOPS[s + 1][0]) s++;
      var a = STOPS[s], b = STOPS[s + 1];
      var f = (t - a[0]) / (b[0] - a[0]);
      lutR[i] = a[1] + (b[1] - a[1]) * f;
      lutG[i] = a[2] + (b[2] - a[2]) * f;
      lutB[i] = a[3] + (b[3] - a[3]) * f;
      lutA[i] = a[4] + (b[4] - a[4]) * f;
    }
  }

  /* keep the colour ramp useful from 1 cm to tens of metres */
  function updateLutScale() {
    var t = Math.max(0.8, Math.min(8.0, S.maxH * 1.05));
    if (Math.abs(t - lutMax) > lutMax * 0.12) {
      lutMax += (t - lutMax) * 0.3;
      buildLut();
    }
  }

  /* ---------------- build grids ---------------- */
  function setup(factor) {
    modeFactor = factor;
    G = CampusData.build(factor);
    nx = G.nx; ny = G.ny; W = nx + 2; dx = G.dx;
    S = new CampusSolver(G.z, G.bl, nx, ny, dx);
    S.rain = pnum('rain', 60);
    S.loss = pnum('loss', 8);

    // visual grid: 2.5 m for both modes (vf = dx / 2.5)
    vf = Math.max(1, Math.round(dx / 2.5));
    if (small && vf > 3) vf = 3;
    nvx = nx * vf; nvy = ny * vf; visDx = dx / vf;

    canvas.width = nvx; canvas.height = nvy;

    colOff = new Int32Array(nvx); colW = new Float32Array(nvx);
    for (var xv = 0; xv < nvx; xv++) {
      var u = (xv + 0.5) / vf - 0.5;
      var i0 = Math.floor(u); var f = u - i0;
      if (i0 < 0) { i0 = 0; f = 0; }
      if (i0 > nx - 2) { i0 = nx - 2; f = u - i0; if (f > 1) f = 1; if (f < 0) f = 0; }
      colOff[xv] = i0 + 1; colW[xv] = f;
    }
    rowJ0 = new Int32Array(nvy); rowFy = new Float32Array(nvy);
    for (var yv = 0; yv < nvy; yv++) {
      var v = (yv + 0.5) / vf - 0.5;
      var j0 = Math.floor(v); var fy = v - j0;
      if (j0 < 0) { j0 = 0; fy = 0; }
      if (j0 > ny - 2) { j0 = ny - 2; fy = v - j0; if (fy > 1) fy = 1; if (fy < 0) fy = 0; }
      rowJ0[yv] = j0; rowFy[yv] = fy;
    }
    tmpRow = new Float32Array(ny * nvx);
    visMask = new Uint8Array(nvx * nvy);
    noise = new Uint8Array(64 * 64);
    for (var k = 0; k < noise.length; k++) {
      noise[k] = 64 + Math.floor(Math.abs(Math.sin(k * 12.9898) * 43758.5453) % 128);
    }

    buildLut();
    buildBase();
    outImg = ctx.createImageData(nvx, nvy);
    outd = outImg.data;
    return S;
  }

  /* ---------------- static background: hillshade terrain + buildings ------ */
  function buildBase() {
    var off = document.createElement('canvas');
    off.width = nvx; off.height = nvy;
    var octx = off.getContext('2d');
    var img = octx.createImageData(nvx, nvy);
    var d = img.data;

    var z = S.z, hsb = 0;
    var visZ = new Float32Array(nvx * nvy);
    var visB = new Float32Array(nvx * nvy);
    var xv, yv, j0, fy, i0, fx, k, a, b, c, e;

    for (yv = 0; yv < nvy; yv++) {
      j0 = rowJ0[yv]; fy = rowFy[yv];
      var r0 = (j0 + 1) * W, r1 = r0 + W;
      for (xv = 0; xv < nvx; xv++) {
        i0 = colOff[xv]; fx = colW[xv];
        a = z[r0 + i0] + fx * (z[r0 + i0 + 1] - z[r0 + i0]);
        b = z[r1 + i0] + fx * (z[r1 + i0 + 1] - z[r1 + i0]);
        visZ[yv * nvx + xv] = a + fy * (b - a);
        a = S.bl[r0 + i0] + fx * (S.bl[r0 + i0 + 1] - S.bl[r0 + i0]);
        b = S.bl[r1 + i0] + fx * (S.bl[r1 + i0 + 1] - S.bl[r1 + i0]);
        visB[yv * nvx + xv] = a + fy * (b - a);
      }
    }

    var zmin = 1e9, zmax = -1e9;
    for (k = 0; k < visZ.length; k++) {
      if (visZ[k] < zmin) zmin = visZ[k];
      if (visZ[k] > zmax) zmax = visZ[k];
    }
    var zr = Math.max(1, zmax - zmin);

    // light from the north-west
    var lx = -0.55, ly = -0.55, lz = 0.63;
    var ll = Math.sqrt(lx * lx + ly * ly + lz * lz); lx /= ll; ly /= ll; lz /= ll;

    for (yv = 0; yv < nvy; yv++) {
      var yu = yv > 0 ? yv - 1 : 0, yd = yv < nvy - 1 ? yv + 1 : nvy - 1;
      for (xv = 0; xv < nvx; xv++) {
        var xl = xv > 0 ? xv - 1 : 0, xr = xv < nvx - 1 ? xv + 1 : nvx - 1;
        k = yv * nvx + xv;
        var dzdx = (visZ[yv * nvx + xr] - visZ[yv * nvx + xl]) / ((xr - xl) * visDx);
        var dzdy = (visZ[yd * nvx + xv] - visZ[yu * nvx + xv]) / ((yd - yu) * visDx);
        var nX = -dzdx, nY = -dzdy, nZ = 1;
        var nl = Math.sqrt(nX * nX + nY * nY + 1);
        var sh = (nX * lx + nY * ly + nZ * lz) / nl;      // -1 .. 1
        sh = 0.62 + 0.55 * Math.max(0, Math.min(1, (sh + 0.28) / 1.1));

        var u = (visZ[k] - zmin) / zr;
        // muted hypsometric ramp
        var cr = 214 + 0.10 * u * 60 - 12 * u;
        var cg = 224 - 26 * u;
        var cb = 206 - 26 * u;
        cr = 214 - 16 * u + 6 * u * u;
        cg = 224 - 30 * u;
        cb = 204 - 26 * u;

        var bm = visB[k]; if (bm > 1) bm = 1;
        if (bm > 0.15) {
          var q = Math.min(1, (bm - 0.15) * 2.6);
          cr += (72 - cr) * q; cg += (80 - cg) * q; cb += (94 - cb) * q;
          sh *= 1 - 0.25 * q;
        }
        var o = k * 4;
        d[o] = cr * sh; d[o + 1] = cg * sh; d[o + 2] = cb * sh; d[o + 3] = 255;

        var vm = bm * 255; if (vm > 255) vm = 255;
        visMask[k] = vm;
      }
    }
    octx.putImageData(img, 0, 0);

    // campus outline
    var sc = 5 / visDx;
    var ol = G.outline;
    if (ol && ol.length) {
      octx.lineWidth = Math.max(1.2, visDx * 0.6);
      octx.strokeStyle = 'rgba(18,58,110,0.72)';
      octx.setLineDash([6, 5]);
      octx.beginPath();
      octx.moveTo(ol[0][0] * sc, ol[0][1] * sc);
      for (var i = 1; i < ol.length; i++) octx.lineTo(ol[i][0] * sc, ol[i][1] * sc);
      octx.stroke();
      octx.setLineDash([]);
    }

    // scale bar (200 m) + north arrow
    var barM = 200, barPx = barM / visDx;
    var bx = 16, by = nvy - 20;
    octx.fillStyle = 'rgba(255,255,255,0.78)';
    octx.fillRect(bx - 3, by - 3, barPx + 6, 10);
    octx.fillStyle = '#12293c';
    octx.fillRect(bx, by, barPx, 4);
    octx.font = '600 ' + Math.round(Math.max(11, visDx * 5.4)) + 'px system-ui, sans-serif';
    octx.fillStyle = 'rgba(255,255,255,0.85)';
    octx.fillText(barM + ' m', bx + barPx + 8, by + 8);

    var fs = Math.round(Math.max(12, visDx * 6));
    octx.font = '700 ' + fs + 'px system-ui, sans-serif';
    octx.fillStyle = 'rgba(255,255,255,0.85)';
    octx.fillText('N', nvx - fs * 1.5, 18 + fs);
    octx.beginPath();
    octx.moveTo(nvx - fs * 1.0, fs * 0.55);
    octx.lineTo(nvx - fs * 1.5, 18 + fs * 1.15);
    octx.lineTo(nvx - fs * 0.5, 18 + fs * 1.15);
    octx.closePath();
    octx.fill();

    base = octx.getImageData(0, 0, nvx, nvy).data;
  }

  /* ---------------- render one frame ---------------- */
  function render() {
    var h = S.h, xv, yv, k, r, f;
    outd.set(base);

    // pass 1: horizontal bilinear interpolation into tmpRow
    for (var j = 0; j < ny; j++) {
      r = (j + 1) * W;
      var tb = j * nvx;
      for (xv = 0; xv < nvx; xv++) {
        k = r + colOff[xv];
        tmpRow[tb + xv] = h[k] + colW[xv] * (h[k + 1] - h[k]);
      }
    }

    // pass 2: vertical interpolation + colour compositing
    var p, o, ra, rb, hgt, idx, al, m, nz, br, bg, bb;
    for (yv = 0; yv < nvy; yv++) {
      ra = rowJ0[yv] * nvx; rb = ra + nvx; f = rowFy[yv];
      p = yv * nvx; o = p * 4;
      var nrow = (yv & 63) << 6;
      for (xv = 0; xv < nvx; xv++, p++, o += 4) {
        hgt = tmpRow[ra + xv] + f * (tmpRow[rb + xv] - tmpRow[ra + xv]);
        if (hgt < H_RENDER) continue;
        idx = (hgt * LUT_INV) | 0; if (idx > 4095) idx = 4095;
        al = lutA[idx]; if (al === 0) continue;
        m = visMask[p];
        if (m > 0) { al = (al * (255 - m)) >> 8; if (al === 0) continue; }
        nz = noise[nrow + (xv & 63)];
        al = (al * (208 + nz)) >> 8;                   // subtle water-surface texture
        br = outd[o]; bg = outd[o + 1]; bb = outd[o + 2];
        outd[o]     = br + (((lutR[idx] - br) * al) >> 8);
        outd[o + 1] = bg + (((lutG[idx] - bg) * al) >> 8);
        outd[o + 2] = bb + (((lutB[idx] - bb) * al) >> 8);
      }
    }
    ctx.putImageData(outImg, 0, 0);
  }

  /* ---------------- readout ---------------- */
  function fmtTime(t) {
    var m = Math.floor(t / 60), s = Math.floor(t % 60);
    return (m < 10 ? '0' : '') + m + ':' + (s < 10 ? '0' : '') + s;
  }
  function updateReadout() {
    var ovf = document.documentElement.scrollWidth - document.documentElement.clientWidth;
    $('r-max').textContent = S.maxH.toFixed(3) + ' m';
    $('r-time').textContent = fmtTime(S.t);
    $('r-wet').textContent = (100 * S.wetCells / (nx * ny)).toFixed(1) + ' %';
    $('r-grid').textContent = nx + '×' + ny + ' = ' + (nx * ny) + ' @' + dx + ' m';
    $('r-dt').textContent = S.lastDt.toFixed(3) + ' s' + (S.lastDt >= S.dtMax - 1e-9 ? ' (上限)' : '');
    $('r-sub').textContent = lastSteps ? (lastSteps + ' 步 / 帧') : '—';
    $('r-speed').textContent = S.maxSpeed.toFixed(2) + ' m/s';
    $('r-fps').textContent = fps > 0 ? (fps.toFixed(0) + ' fps') : '—';
    $('r-diag').textContent =
      '求解器 ' + (msPerStep ? msPerStep.toFixed(2) : '—') + ' ms/步 · 累计 ' + S.steps +
      ' 步 · NaN ' + S.nanCount + ' · 渲染网格 ' + nvx + '×' + nvy + ' (' + visDx.toFixed(2) + ' m)' +
      (ovf > 0 ? ' · 横向溢出 ' + ovf + ' px' : '') + (window.__bench ? ' · ' + window.__bench : '');
  }

  /* ---------------- main loop ---------------- */
  function frame(ts) {
    raf = requestAnimationFrame(frame);
    var now = (ts === undefined ? performance.now() : ts);
    if (fpsT) {
      fpsAcc += now - fpsT; fpsN++;
      if (fpsN >= 20) { fps = 1000 / (fpsAcc / fpsN); fpsAcc = 0; fpsN = 0; }
    }
    fpsT = now;

    if (playing) {
      var r = S.advance(simPerFrame, budgetMs);
      lastSteps = r.steps;
      if (r.steps > 0) { msPerStep = r.ms / r.steps; dirty = true; }
      if (S.t >= 3600) setPlaying(false);           // 60 min cap
    }
    if (S) updateLutScale();
    if (dirty) { render(); dirty = false; }
    if (++frameNo % 2 === 0) updateReadout();
  }

  function setPlaying(v) {
    playing = v;
    $('btn-play').textContent = v ? '⏸ 暂停' : '▶ 继续';
    $('btn-play').className = v ? 'primary' : '';
  }

  /* ---------------- UI wiring ---------------- */
  function wire() {
    var rIn = $('rain'), lIn = $('loss');
    rIn.value = S.rain; lIn.value = S.loss;
    $('rain-v').textContent = S.rain.toFixed(0) + ' mm/h';
    $('loss-v').textContent = S.loss.toFixed(0) + ' mm/h';

    rIn.addEventListener('input', function () {
      S.rain = parseFloat(rIn.value);
      $('rain-v').textContent = S.rain.toFixed(0) + ' mm/h';
    });
    lIn.addEventListener('input', function () {
      S.loss = parseFloat(lIn.value);
      $('loss-v').textContent = S.loss.toFixed(0) + ' mm/h';
    });

    $('btn-play').addEventListener('click', function () { setPlaying(!playing); });
    $('btn-reset').addEventListener('click', function () {
      S.rain = parseFloat(rIn.value); S.loss = parseFloat(lIn.value);
      S.reset(); lastSteps = 0; msPerStep = 0; dirty = true; updateReadout();
    });

    var b10 = $('m10'), b5 = $('m5');
    if (small) { b5.disabled = true; b5.title = '5 m 网格仅供桌面端'; }
    function chooseMode(factor) {
      if (small && factor === 1) return;
      b10.className = factor === 2 ? 'on' : '';
      b5.className = factor === 1 ? 'on' : '';
      var rain = S.rain, loss = S.loss, wasPlaying = playing;
      setup(factor);
      S.rain = rain; S.loss = loss;
      b10.className = factor === 2 ? 'on' : '';
      b5.className = factor === 1 ? 'on' : '';
      lastSteps = 0; msPerStep = 0; dirty = true;
      setPlaying(wasPlaying);
      updateReadout();
    }
    b10.addEventListener('click', function () { chooseMode(2); });
    b5.addEventListener('click', function () { chooseMode(1); });
    $('m10').className = 'on';
  }

  /* ---------------- boot ---------------- */
  function boot() {
    var factor = 2;
    if (P.mode === '5' && !small) factor = 1;
    setup(factor);
    S.rain = pnum('rain', 60);
    S.loss = pnum('loss', 8);
    $('rain').value = S.rain; $('loss').value = S.loss;

    if (P.run) {                                  // jump to a given simulated time
      var target = Math.min(pnum('run', 0), 7200);
      S.advance(target, 1e9);
      S.refreshStats();
      lutMax = Math.max(0.8, Math.min(8.0, S.maxH * 1.05));
      buildLut();
    }
    if (P.pause !== '0' && P.run) playing = false; else playing = P.pause !== '1';

    if (P.bench) {                                // render benchmark (?bench=1)
      var t0 = performance.now();
      for (var bi = 0; bi < 40; bi++) render();
      var dt = (performance.now() - t0) / 40;
      var t1 = performance.now();
      for (var bj = 0; bj < 20; bj++) S.step(S.cflDt());
      var dp = (performance.now() - t1) / 20;
      window.__bench = 'bench: 渲染 ' + dt.toFixed(2) + ' ms/帧 · 物理 ' + dp.toFixed(2) + ' ms/步';
    }

    wire();
    S.refreshStats();
    setPlaying(playing);
    render(); updateReadout();
    raf = requestAnimationFrame(frame);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', boot);
  } else { boot(); }

})();
