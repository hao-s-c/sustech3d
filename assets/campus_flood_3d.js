/* ============================================================================
 *  campus_flood_3d.js -- Three.js rendering layer for the campus flood demo
 *
 *  Physics is UNCHANGED (campus_flood_solver.js: 2D shallow water, finite
 *  volume).  Only a boundary-inflow source term was added to the solver; this
 *  file drives it and maps the water depth h onto a 3D water surface:
 *      waterY = terrainY + h * exag + lift
 *
 *  Scene contents
 *    - terrain   : 10 m mesh from the packed DEM, coloured grass / paved / water
 *    - buildings : OSM footprints from sunjinghang2008/sustech-campus
 *                  extruded to prisms with per-facade colour + window bands
 *    - trees     : low-poly InstancedMesh (trunk + canopy)
 *    - pipes     : schematic drainage rings around every building (toggleable)
 *    - inflow    : 16 pickable boundary segments, each with its own Q
 *  No velocity arrows, no external assets, works from file:// (no modules/fetch)
 * ========================================================================== */
(function () {
  'use strict';

  var $ = function (id) { return document.getElementById(id); };

  /* ---------------- URL parameters ---------------- */
  var P = {};
  (function () {
    var q = location.search.replace(/^\?/, '').split('&');
    for (var i = 0; i < q.length; i++) {
      var kv = q[i].split('=');
      if (kv[0]) P[decodeURIComponent(kv[0])] = decodeURIComponent(kv[1] || '');
    }
  })();
  function pnum(k, d) { var v = parseFloat(P[k]); return isFinite(v) ? v : d; }

  var IS_MOBILE = Math.min(window.innerWidth, screen.width || 9999) < 700 ||
                  /Mobi|Android|iPhone|iPad|iPod/i.test(navigator.userAgent);

  /* ---------------- constants ---------------- */
  var WORLD_W = 1630.0, WORLD_H = 1880.0;
  var MESH_STEP = 10.0;
  var WATER_LIFT = 0.06;
  var H_MIN = 0.0025;
  var GATE_H = 78.0;                    // visual height of an inflow gate (m)
  var Q_MAX = 200.0;                    // m3/s per segment (UI + solver cap)  [was 20]
  var RAIN_MAX = 12000.0;               // mm/h slider ceiling (chips can push here)

  // simplified facade palettes: [wall, roof, window]
  var FACADE_STYLE = [
    [[0.86, 0.85, 0.82], [0.70, 0.69, 0.66], [0.40, 0.53, 0.66]],  // research
    [[0.85, 0.72, 0.60], [0.64, 0.53, 0.43], [0.44, 0.49, 0.55]],  // industrial
    [[0.90, 0.88, 0.84], [0.69, 0.65, 0.61], [0.37, 0.49, 0.65]],  // dorm
    [[0.74, 0.80, 0.86], [0.56, 0.62, 0.68], [0.32, 0.46, 0.60]],  // science
    [[0.88, 0.76, 0.56], [0.68, 0.56, 0.38], [0.39, 0.45, 0.51]],  // ochre
    [[0.80, 0.83, 0.86], [0.60, 0.68, 0.76], [0.35, 0.49, 0.61]],  // gym
    [[0.90, 0.86, 0.78], [0.72, 0.68, 0.60], [0.33, 0.43, 0.53]],  // lynn
    [[0.86, 0.80, 0.76], [0.68, 0.62, 0.58], [0.39, 0.45, 0.53]],  // hall
    [[0.84, 0.86, 0.88], [0.64, 0.68, 0.72], [0.35, 0.47, 0.59]],  // screen
    [[0.88, 0.86, 0.82], [0.68, 0.66, 0.62], [0.39, 0.49, 0.59]],  // center
    [[0.87, 0.84, 0.78], [0.70, 0.66, 0.58], [0.35, 0.45, 0.55]],  // yidan
    [[0.78, 0.86, 0.88], [0.58, 0.70, 0.74], [0.33, 0.51, 0.61]]   // pool
  ];
  var FACADE_NAME = ['教学楼/科研', '生活服务', '宿舍', '理学院', '工学院', '体育馆',
                     '琳恩图书馆', '会堂', '行政楼', '中心', '一丹图书馆', '游泳馆'];

  /* ---------------- state ---------------- */
  var canvas, renderer, scene, cam, ray;
  var terrainMesh, waterMesh, buildingMesh, outlineLine;
  var treeTrunk = null, treeCanopy = null;
  var pipesLine = null, pipeHi = null;
  var waterGeom, waterPosAttr, waterDepAttr;
  var S, SW, nx, ny, dx, ms;
  var mx, my, meshElev, meshX, meshZ, visDx;
  var waterPos, waterDep;
  var exag = 1.0;
  var SCENE = null, pavedMask = null, waterMask = null;
  var triBuilding = null;                 // triangle index -> building index
  var pipeRange = [];                     // building index -> [v0, v1) in pipe verts
  var pipeVerts = null;

  var segs = [];                          // boundary inflow segments
  var selSeg = -1, selBld = -1, hoverSeg = -1;

  var playing = true, dirty = true;
  var modeFactor = 2;
  var simPerFrame = 2.0, solverBudgetMs = 12;
  var lastSteps = 0, msPerStep = 0;
  var fps = 0, fpsAcc = 0, fpsN = 0, fpsT = 0, frameNo = 0;
  var uTime = { value: 0 };
  var hScale = 1.2, hScaleTarget = 1.2;   // water colour ramp upper bound (m)

  /* ======================================================================
   *  camera controller (orbit + pan + zoom, mouse & touch)
   * ==================================================================== */
  var view = { target: new THREE.Vector3(WORLD_W / 2, 60, WORLD_H / 2),
               dist: 2500, azim: -0.72, polar: 0.95 };
  var POLAR_MIN = 0.10, POLAR_MAX = 1.36, DIST_MIN = 220, DIST_MAX = 5400;

  function applyView() {
    var sp = Math.sin(view.polar), cp = Math.cos(view.polar);
    cam.position.set(
      view.target.x + view.dist * sp * Math.sin(view.azim),
      view.target.y + view.dist * cp,
      view.target.z + view.dist * sp * Math.cos(view.azim));
    cam.lookAt(view.target);
  }
  function clampView() {
    if (view.polar < POLAR_MIN) view.polar = POLAR_MIN;
    if (view.polar > POLAR_MAX) view.polar = POLAR_MAX;
    if (view.dist < DIST_MIN) view.dist = DIST_MIN;
    if (view.dist > DIST_MAX) view.dist = DIST_MAX;
    view.target.x = Math.max(-200, Math.min(WORLD_W + 200, view.target.x));
    view.target.z = Math.max(-200, Math.min(WORLD_H + 200, view.target.z));
    view.target.y = Math.max(0, Math.min(200, view.target.y));
  }
  function resetView() {
    view.dist = (IS_MOBILE ? 2900 : 2500);
    view.azim = -0.72;
    view.polar = IS_MOBILE ? 0.80 : 0.95;
    view.target.set(WORLD_W / 2, 60, WORLD_H / 2);
    clampView();
  }

  var pointers = new Map(), pLast = null, pinchPrev = 0;
  var down0 = null;

  function groundBasis() {
    var fwd = new THREE.Vector3();
    cam.getWorldDirection(fwd); fwd.y = 0;
    if (fwd.lengthSq() < 1e-9) fwd.set(0, 0, -1);
    fwd.normalize();
    var right = new THREE.Vector3().crossVectors(fwd, new THREE.Vector3(0, 1, 0)).normalize();
    return { fwd: fwd, right: right };
  }
  function worldPerPixel() {
    var hPx = canvas.clientHeight || 600;
    return 2 * Math.tan(cam.fov * Math.PI / 360) * view.dist / hPx;
  }
  function panPixels(dxPix, dyPix) {
    var b = groundBasis(), wpp = worldPerPixel();
    view.target.addScaledVector(b.right, -dxPix * wpp);
    view.target.addScaledVector(b.fwd, dyPix * wpp);
    clampView();
  }
  function moveForward(m) {
    var b = groundBasis();
    view.target.addScaledVector(b.fwd, m);
    clampView();
  }

  /* ---------- picking ---------- */
  function pickSegment(clientX, clientY) {
    var rect = canvas.getBoundingClientRect();
    var px = clientX - rect.left, py = clientY - rect.top;
    var best = -1, bestD = 1e9, thr = IS_MOBILE ? 56 : 40;
    var v = new THREE.Vector3();
    for (var i = 0; i < segs.length; i++) {
      v.copy(segs[i].center).project(cam);
      if (v.z > 1) continue;
      var sx = (v.x * 0.5 + 0.5) * rect.width;
      var sy = (-v.y * 0.5 + 0.5) * rect.height;
      var d = Math.hypot(sx - px, sy - py);
      if (d < bestD) { bestD = d; best = i; }
    }
    return bestD <= thr ? best : -1;
  }
  function pickBuilding(clientX, clientY) {
    if (!buildingMesh) return -1;
    var rect = canvas.getBoundingClientRect();
    var ndc = new THREE.Vector2(
      ((clientX - rect.left) / rect.width) * 2 - 1,
      -((clientY - rect.top) / rect.height) * 2 + 1);
    ray.setFromCamera(ndc, cam);
    var hits = ray.intersectObject(buildingMesh, false);
    if (!hits.length) return -1;
    var f = hits[0].faceIndex;
    if (f == null || !triBuilding) return -1;
    return triBuilding[f] === undefined ? -1 : triBuilding[f];
  }

  function setHover(i) {
    if (i === hoverSeg) return;
    hoverSeg = i;
    paintSegments();
    canvas.style.cursor = (i >= 0) ? 'pointer' : '';
  }

  function handleClick(clientX, clientY) {
    var si = pickSegment(clientX, clientY);
    if (si >= 0) { selectSegment(si); return; }
    var bi = pickBuilding(clientX, clientY);
    if (bi >= 0) { selectBuilding(bi); return; }
    selectBuilding(-1);
  }

  function installControls() {
    canvas.addEventListener('contextmenu', function (e) { e.preventDefault(); });

    canvas.addEventListener('pointerdown', function (e) {
      canvas.setPointerCapture(e.pointerId);
      pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (pointers.size === 2) {
        var v = Array.from(pointers.values());
        pinchPrev = Math.hypot(v[0].x - v[1].x, v[0].y - v[1].y);
      }
      down0 = { x: e.clientX, y: e.clientY, t: Date.now(), moved: 0 };
      pLast = { x: e.clientX, y: e.clientY, pan: e.button === 2 || e.button === 1 || e.shiftKey };
    });

    canvas.addEventListener('pointermove', function (e) {
      if (!pointers.has(e.pointerId)) return;
      var prev = pointers.get(e.pointerId);
      var dxp = e.clientX - prev.x, dyp = e.clientY - prev.y;
      pointers.set(e.pointerId, { x: e.clientX, y: e.clientY });
      if (down0) down0.moved += Math.abs(dxp) + Math.abs(dyp);

      if (pointers.size >= 2) {
        var v = Array.from(pointers.values());
        var spread = Math.hypot(v[0].x - v[1].x, v[0].y - v[1].y);
        if (pinchPrev > 0 && spread > 0) { view.dist *= pinchPrev / spread; clampView(); }
        pinchPrev = spread;
        panPixels(dxp * 0.5, dyp * 0.5);
        return;
      }
      if (pLast && pLast.pan) panPixels(dxp, dyp);
      else { view.azim -= dxp * 0.005; view.polar -= dyp * 0.005; clampView(); }
      if (e.pointerType === 'mouse' && !pLast.pan) setHover(pickSegment(e.clientX, e.clientY));
    });

    function release(e) {
      var was = pointers.has(e.pointerId);
      pointers.delete(e.pointerId);
      if (pointers.size < 2) pinchPrev = 0;
      if (pointers.size === 0) {
        pLast = null;
        if (was && down0 && down0.moved < 7 && Date.now() - down0.t < 500) {
          handleClick(e.clientX, e.clientY);
        }
        down0 = null;
      }
    }
    canvas.addEventListener('pointerup', release);
    canvas.addEventListener('pointercancel', release);
    canvas.addEventListener('pointerleave', release);

    canvas.addEventListener('wheel', function (e) {
      e.preventDefault();
      var d = e.deltaMode === 1 ? e.deltaY * 16 : e.deltaY;
      view.dist *= Math.exp(d * 0.0011);
      clampView();
    }, { passive: false });

    canvas.addEventListener('dblclick', function () { resetView(); });

    window.addEventListener('keydown', function (e) {
      var k = e.key.toLowerCase(), used = true;
      if (k === 'w' || k === 'arrowup') moveForward(120);
      else if (k === 's' || k === 'arrowdown') moveForward(-120);
      else if (k === 'a' || k === 'arrowleft') panPixels(-90, 0);
      else if (k === 'd' || k === 'arrowright') panPixels(90, 0);
      else if (k === 'q') view.azim += 0.12;
      else if (k === 'e') view.azim -= 0.12;
      else if (k === '+' || k === '=') view.dist *= 0.88;
      else if (k === '-' || k === '_') view.dist *= 1.14;
      else if (k === ' ') { setPlaying(!playing); }
      else used = false;
      if (used) { e.preventDefault(); clampView(); }
    });
  }

  /* ======================================================================
   *  terrain
   * ==================================================================== */
  function sampleElev(x, z) {
    var fx = x / MESH_STEP - 0.5, fz = z / MESH_STEP - 0.5;
    var i0 = Math.floor(fx), j0 = Math.floor(fz);
    var tx = fx - i0, tz = fz - j0;
    if (i0 < 0) { i0 = 0; tx = 0; }
    if (j0 < 0) { j0 = 0; tz = 0; }
    if (i0 > mx - 2) { i0 = mx - 2; tx = Math.min(1, Math.max(0, fx - i0)); }
    if (j0 > my - 2) { j0 = my - 2; tz = Math.min(1, Math.max(0, fz - j0)); }
    var a = meshElev[j0 * mx + i0], b = meshElev[j0 * mx + i0 + 1];
    var c = meshElev[(j0 + 1) * mx + i0], d = meshElev[(j0 + 1) * mx + i0 + 1];
    return (a + tx * (b - a)) + tz * ((c + tx * (d - c)) - (a + tx * (b - a)));
  }

  function buildTerrainGeometry() {
    var N = mx * my;
    var pos = new Float32Array(N * 3), col = new Float32Array(N * 3);
    var zmin = 1e9, zmax = -1e9, k;
    for (k = 0; k < N; k++) {
      if (meshElev[k] < zmin) zmin = meshElev[k];
      if (meshElev[k] > zmax) zmax = meshElev[k];
    }
    var zr = Math.max(1, zmax - zmin);
    for (var j = 0; j < my; j++) {
      for (var i = 0; i < mx; i++) {
        k = j * mx + i;
        pos[k * 3] = meshX[i];
        pos[k * 3 + 1] = meshElev[k];
        pos[k * 3 + 2] = meshZ[j];
        var t = (meshElev[k] - zmin) / zr;
        var r, g, b;
        if (waterMask && waterMask[k]) {          // pond / lake surface
          r = 0.13; g = 0.32; b = 0.42;
        } else if (pavedMask && pavedMask[k]) {   // roads / paved
          r = 0.47 + 0.06 * t; g = 0.48 + 0.06 * t; b = 0.49 + 0.06 * t;
        } else {                                  // grass / vegetated ground
          r = 0.27 + 0.34 * t; g = 0.40 + 0.22 * t; b = 0.22 + 0.26 * t;
        }
        col[k * 3] = r; col[k * 3 + 1] = g; col[k * 3 + 2] = b;
      }
    }
    var idx = new Uint16Array((mx - 1) * (my - 1) * 6), n = 0;
    for (j = 0; j < my - 1; j++) {
      for (i = 0; i < mx - 1; i++) {
        var a = j * mx + i, bb = a + 1, c = a + mx, d = c + 1;
        idx[n++] = a; idx[n++] = c; idx[n++] = bb;
        idx[n++] = bb; idx[n++] = c; idx[n++] = d;
      }
    }
    var g2 = new THREE.BufferGeometry();
    g2.setAttribute('position', new THREE.BufferAttribute(pos, 3));
    g2.setAttribute('color', new THREE.BufferAttribute(col, 3));
    g2.setIndex(new THREE.BufferAttribute(idx, 1));
    g2.computeVertexNormals();
    return g2;
  }

  /* ======================================================================
   *  buildings: facades with colour + window bands, merged into one mesh
   * ==================================================================== */
  /* drop consecutive duplicates and the closing point (three mutates the ring) */
  function normRing(src) {
    var out = [], i;
    for (i = 0; i < src.length; i++) {
      var p = src[i], q = out.length ? out[out.length - 1] : null;
      if (q && Math.abs(q[0] - p[0]) < 1e-6 && Math.abs(q[1] - p[1]) < 1e-6) continue;
      out.push(p);
    }
    while (out.length > 1) {
      var a = out[0], b = out[out.length - 1];
      if (Math.abs(a[0] - b[0]) < 1e-6 && Math.abs(a[1] - b[1]) < 1e-6) out.pop();
      else break;
    }
    return out;
  }

  function buildingsGeometry() {
    if (!SCENE) return null;
    var B = SCENE.buildings;
    var pos = [], nor = [], col = [];
    triBuilding = [];

    function tri(ax, ay, az, bx, by, bz, cx, cy, cz, r, g, b, bi) {
      var ux = bx - ax, uy = by - ay, uz = bz - az;
      var vx = cx - ax, vy = cy - ay, vz = cz - az;
      var nX = uy * vz - uz * vy, nY = uz * vx - ux * vz, nZ = ux * vy - uy * vx;
      var l = Math.sqrt(nX * nX + nY * nY + nZ * nZ) || 1;
      nX /= l; nY /= l; nZ /= l;
      pos.push(ax, ay, az, bx, by, bz, cx, cy, cz);
      nor.push(nX, nY, nZ, nX, nY, nZ, nX, nY, nZ);
      col.push(r, g, b, r, g, b, r, g, b);
      triBuilding.push(bi);
    }
    function quad(p0, y0a, y1a, p1, cw, bi) {   // vertical wall strip between y0a..y1a
      tri(p0[0], y0a, p0[1], p1[0], y0a, p1[1], p1[0], y1a, p1[1], cw[0], cw[1], cw[2], bi);
      tri(p0[0], y0a, p0[1], p1[0], y1a, p1[1], p0[0], y1a, p0[1], cw[0], cw[1], cw[2], bi);
    }

    for (var bi = 0; bi < B.length; bi++) {
      var bld = B[bi], pts = normRing(bld.p), n = pts.length;
      if (n < 3) continue;
      var zlow = 1e9, i;
      for (i = 0; i < n; i++) {
        var e = sampleElev(pts[i][0], pts[i][1]);
        if (e < zlow) zlow = e;
      }
      var base = zlow - 3.0, top = zlow + bld.h;
      var st = FACADE_STYLE[bld.f] || FACADE_STYLE[0];
      var nf = Math.round(bld.h / 6); if (nf < 1) nf = 1; if (nf > 6) nf = 6;
      var bh = (top - base) / nf;

      for (i = 0; i < n; i++) {
        var p0 = pts[i], p1 = pts[(i + 1) % n];
        for (var kf = 0; kf < nf; kf++) {
          var y0 = base + kf * bh, y1 = y0 + bh;
          if (kf === 0) {                      // ground floor: solid wall
            quad(p0, y0, y1, p1, st[0], bi);
          } else {                             // upper floors: wall + window band
            var ym = y0 + bh * 0.58;
            quad(p0, y0, ym, p1, st[0], bi);
            quad(p0, ym, y1, p1, st[2], bi);
          }
        }
      }
      // roof
      var contour = [];
      for (i = 0; i < n; i++) contour.push(new THREE.Vector2(pts[i][0], pts[i][1]));
      var faces = THREE.ShapeUtils.triangulateShape(contour, []);
      if (!faces || faces.length !== n - 2) {
        faces = [];
        for (i = 1; i < n - 1; i++) faces.push([0, i, i + 1]);
      }
      for (i = 0; i < faces.length; i++) {
        var f = faces[i];
        tri(contour[f[0]].x, top, contour[f[0]].y,
            contour[f[1]].x, top, contour[f[1]].y,
            contour[f[2]].x, top, contour[f[2]].y,
            st[1][0], st[1][1], st[1][2], bi);
      }
    }

    var g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(pos), 3));
    g.setAttribute('normal', new THREE.BufferAttribute(new Float32Array(nor), 3));
    g.setAttribute('color', new THREE.BufferAttribute(new Float32Array(col), 3));
    g.computeBoundingSphere();
    return g;
  }

  /* ======================================================================
   *  trees (low-poly, instanced)
   * ==================================================================== */
  function buildTrees() {
    if (!SCENE || !SCENE.trees.length) return;
    var list = SCENE.trees, step = IS_MOBILE ? 2 : 1;
    var n = Math.ceil(list.length / step), c = 0;
    while (c * step < list.length) c++;
    n = c;

    var trunkGeo = new THREE.CylinderGeometry(0.45, 0.8, 4.6, 5, 1, true);
    trunkGeo.translate(0, 2.3, 0);
    var canopyGeo = new THREE.IcosahedronGeometry(4.4, 0);
    canopyGeo.translate(0, 7.6, 0);

    treeTrunk = new THREE.InstancedMesh(trunkGeo,
      new THREE.MeshLambertMaterial({ color: 0x59452f }), n);
    treeCanopy = new THREE.InstancedMesh(canopyGeo,
      new THREE.MeshLambertMaterial({ color: 0x3d7a3a, flatShading: true }), n);
    treeTrunk.frustumCulled = false;
    treeCanopy.frustumCulled = false;

    var m4 = new THREE.Matrix4(), q = new THREE.Quaternion();
    var pos = new THREE.Vector3(), scl = new THREE.Vector3();
    var idx = 0;
    for (var i = 0; i < list.length; i += step) {
      var t = list[i];
      var y = sampleElev(t[0], t[1]);
      var s = t[2];
      pos.set(t[0], y - 0.4, t[1]);
      scl.set(s, s, s);
      m4.compose(pos, q, scl);
      treeTrunk.setMatrixAt(idx, m4);
      treeCanopy.setMatrixAt(idx, m4);
      idx++;
    }
    treeTrunk.count = idx; treeCanopy.count = idx;
    treeTrunk.instanceMatrix.needsUpdate = true;
    treeCanopy.instanceMatrix.needsUpdate = true;
    scene.add(treeTrunk);
    scene.add(treeCanopy);
  }

  /* ======================================================================
   *  schematic drainage pipes (pure visual, never touches the physics)
   * ==================================================================== */
  function buildPipes() {
    if (!SCENE || !SCENE.pipes.length) return;
    var P0 = SCENE.pipes, owner = SCENE.pipeOwner || [];
    var v = [], i, k;
    pipeRange = [];
    for (i = 0; i < P0.length; i++) {
      var poly = P0[i];
      var start = v.length / 3;
      for (k = 0; k < poly.length; k++) {
        v.push(poly[k][0], sampleElev(poly[k][0], poly[k][1]) + 1.7, poly[k][1]);
      }
      var end = v.length / 3;
      if (owner[i] >= 0) pipeRange[owner[i]] = [start, end];
    }
    pipeVerts = new Float32Array(v);
    var g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.BufferAttribute(pipeVerts, 3));
    pipesLine = new THREE.LineSegments(g, new THREE.LineBasicMaterial({
      color: 0x5fd0ff, transparent: true, opacity: 0.42, depthWrite: false
    }));
    pipesLine.frustumCulled = false;
    scene.add(pipesLine);

    pipeHi = new THREE.LineSegments(new THREE.BufferGeometry(), new THREE.LineBasicMaterial({
      color: 0xffd166, transparent: true, opacity: 0.95, depthWrite: false
    }));
    pipeHi.frustumCulled = false;
    pipeHi.visible = false;
    scene.add(pipeHi);
  }

  function highlightPipe(bi) {
    if (!pipeHi) return;
    if (bi < 0 || !pipeRange[bi]) { pipeHi.visible = false; return; }
    var r = pipeRange[bi], seg = [];
    for (var k = r[0]; k < r[1] - 1; k++) {
      seg.push(pipeVerts[k * 3], pipeVerts[k * 3 + 1] + 0.4, pipeVerts[k * 3 + 2]);
      seg.push(pipeVerts[(k + 1) * 3], pipeVerts[(k + 1) * 3 + 1] + 0.4, pipeVerts[(k + 1) * 3 + 2]);
    }
    var g = new THREE.BufferGeometry();
    g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(seg), 3));
    pipeHi.geometry.dispose();
    pipeHi.geometry = g;
    pipeHi.visible = pipesLine ? pipesLine.visible : true;
  }

  /* ======================================================================
   *  boundary inflow segments (16 pickable segments on the domain rim)
   * ==================================================================== */
  var SIDE_NAME = ['北边', '南边', '西边', '东边'];

  function disposeSegs() {
    for (var i = 0; i < segs.length; i++) {
      if (segs[i].mesh) {
        scene.remove(segs[i].mesh);
        segs[i].mesh.geometry.dispose();
        segs[i].mesh.material.dispose();
      }
      if (segs[i].marker) {
        scene.remove(segs[i].marker);
        segs[i].marker.geometry.dispose();
        segs[i].marker.material.dispose();
      }
    }
    segs = [];
  }

  function buildSegments() {
    disposeSegs();
    var perSide = 4, i0, j0, k;
    // definition: side, cell range (grid indices), rim coordinate
    for (var s = 0; s < 4; s++) {
      var n = (s < 2) ? nx : ny;
      for (var t = 0; t < perSide; t++) {
        var a = Math.floor(n * t / perSide), b = Math.floor(n * (t + 1) / perSide);
        var cells = [];
        if (s === 0) for (i0 = a; i0 < b; i0++) cells.push(0 * nx + i0);                 // north
        if (s === 1) for (i0 = a; i0 < b; i0++) cells.push((ny - 1) * nx + i0);           // south
        if (s === 2) for (j0 = a; j0 < b; j0++) cells.push(j0 * nx + 0);                  // west
        if (s === 3) for (j0 = a; j0 < b; j0++) cells.push(j0 * nx + (nx - 1));           // east
        var seg = {
          side: s, idx: t, name: SIDE_NAME[s] + '段 ' + (t + 1),
          cells: cells, q: 4.0, on: false, mesh: null,
          center: new THREE.Vector3()
        };
        segs.push(seg);
      }
    }
    // ribbon geometry following the terrain + pick helper
    for (k = 0; k < segs.length; k++) {
      var sg = segs[k];
      var pts = [], vv = [];
      var gi, gj;
      for (var c = 0; c < sg.cells.length; c++) {
        gi = sg.cells[c] % nx; gj = Math.floor(sg.cells[c] / nx);
        pts.push([meshX[gi], meshZ[gj]]);
      }
      if (!pts.length) continue;
      // boundary polyline of the segment
      var line = [];
      for (c = 0; c < pts.length; c++) line.push(pts[c]);
      var nrm;                                   // outward direction
      if (sg.side === 0) nrm = [0, -1];
      else if (sg.side === 1) nrm = [0, 1];
      else if (sg.side === 2) nrm = [-1, 0];
      else nrm = [1, 0];

      // build a ribbon: for each consecutive pair make a 4-vertex wall
      for (c = 0; c + 1 < line.length; c++) {
        var A = line[c], Bp = line[c + 1];
        var ya = sampleElev(A[0], A[1]), yb = sampleElev(Bp[0], Bp[1]);
        var y0a = ya - 1.0, y1a = ya + GATE_H;
        var y0b = yb - 1.0, y1b = yb + GATE_H;
        vv.push(A[0], y0a, A[1], Bp[0], y0b, Bp[1], Bp[0], y1b, Bp[1]);
        vv.push(A[0], y0a, A[1], Bp[0], y1b, Bp[1], A[0], y1a, A[1]);
      }
      var g = new THREE.BufferGeometry();
      g.setAttribute('position', new THREE.BufferAttribute(new Float32Array(vv), 3));
      g.computeVertexNormals();
      var mat = new THREE.MeshBasicMaterial({
        color: 0x8fc4e8, transparent: true, opacity: 0.5,
        side: THREE.DoubleSide, depthWrite: false
      });
      var mesh = new THREE.Mesh(g, mat);
      mesh.renderOrder = 3;
      scene.add(mesh);
      sg.mesh = mesh;

      // pick anchor: segment midpoint, 26 m above terrain
      var mid = line[Math.floor(line.length / 2)];
      sg.center.set(mid[0], sampleElev(mid[0], mid[1]) + 26, mid[1]);

      // tall marker so the segment is obvious and easy to tap from far away
      var mgeo = new THREE.ConeGeometry(7.0, 26.0, 4, 1);
      mgeo.rotateX(Math.PI);
      mgeo.translate(0, 13.0, 0);
      var mmat = new THREE.MeshBasicMaterial({
        color: 0x8fc4e8, transparent: true, opacity: 0.95, depthWrite: false
      });
      var mk = new THREE.Mesh(mgeo, mmat);
      mk.position.set(sg.center.x, sampleElev(sg.center.x, sg.center.z) + 6, sg.center.z);
      mk.renderOrder = 4;
      scene.add(mk);
      sg.marker = mk;
    }
    paintSegments();
  }

  function paintSegments() {
    for (var i = 0; i < segs.length; i++) {
      var s = segs[i], m = s.mesh, mk = s.marker;
      if (!m) continue;
      var col, op, mop;
      if (i === selSeg) { col = 0xffc44d; op = 0.9; mop = 1.0; }
      else if (i === hoverSeg) { col = 0xbfe6ff; op = 0.8; mop = 1.0; }
      else if (s.on) { col = 0x3ad6ff; op = 0.66; mop = 0.95; }
      else { col = 0x8fc4e8; op = 0.46; mop = 0.8; }
      m.material.color.setHex(col); m.material.opacity = op;
      if (mk) {
        mk.material.color.setHex(col); mk.material.opacity = mop;
        var sc = (i === selSeg) ? 1.5 : (i === hoverSeg ? 1.3 : 1.0);
        mk.scale.set(sc, sc, sc);
      }
    }
  }

  function selectSegment(i) {
    selSeg = i;
    paintSegments();
    updateSegPanel();
  }
  function selectBuilding(bi) {
    selBld = bi;
    highlightPipe(bi);
    updateBldPanel();
  }

  /* cell indices + per-cell Q for the currently enabled segments */
  function applySources() {
    var cells = [], q = [];
    for (var i = 0; i < segs.length; i++) {
      var sg = segs[i];
      if (!sg.on || !(sg.q > 0)) continue;
      var n = 0, c;
      for (c = 0; c < sg.cells.length; c++) {
        var gi = sg.cells[c] % nx, gj = Math.floor(sg.cells[c] / nx);
        var k = (gj + 1) * SW + (gi + 1);
        if (S.bl[k]) continue;                      // buildings / closed cells never fed
        n++;
      }
      if (!n) continue;
      var qc = Math.min(sg.q, Q_MAX) / n;
      for (c = 0; c < sg.cells.length; c++) {
        var gi2 = sg.cells[c] % nx, gj2 = Math.floor(sg.cells[c] / nx);
        var k2 = (gj2 + 1) * SW + (gi2 + 1);
        if (S.bl[k2]) continue;
        cells.push(k2); q.push(qc);
      }
    }
    var tot = S.setSources(cells, q);
    return tot;
  }

  /* ======================================================================
   *  water sheet
   * ==================================================================== */
  var WATER_VS = [
    'attribute float depth;',
    'varying float vDepth;',
    'varying vec3 vPos;',
    'void main() {',
    '  vDepth = depth;',
    '  vPos = position;',
    '  gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0);',
    '}'
  ].join('\n');

  var WATER_FS = [
    'precision highp float;',
    'uniform float uTime;',
    'uniform float uHmax;',
    'uniform float uHmin;',
    'varying float vDepth;',
    'varying vec3 vPos;',
    'void main() {',
    '  if (vDepth < uHmin) discard;',
    '  float t = clamp(log(1.0 + vDepth / 0.02) / log(1.0 + uHmax / 0.02), 0.0, 1.0);',
    '  vec3 c0 = vec3(0.78, 0.91, 0.96);',
    '  vec3 c1 = vec3(0.30, 0.60, 0.85);',
    '  vec3 c2 = vec3(0.02, 0.16, 0.44);',
    '  vec3 col = mix(c0, c1, smoothstep(0.0, 0.45, t));',
    '  col = mix(col, c2, smoothstep(0.45, 1.0, t));',
    '  float rip = sin(vPos.x * 0.33 + uTime * 1.7) * sin(vPos.z * 0.29 - uTime * 1.1);',
    '  col += 0.05 * rip * smoothstep(0.02, 0.35, vDepth);',
    '  vec3 V = normalize(cameraPosition - vPos);',
    '  float fres = pow(1.0 - clamp(V.y, 0.0, 1.0), 2.5);',
    '  col = mix(col, vec3(0.82, 0.89, 0.96), 0.38 * fres);',
    '  float a = mix(0.34, 0.93, smoothstep(0.0, 0.28, t));',
    '  a *= smoothstep(uHmin, uHmin * 6.0, vDepth);',
    '  gl_FragColor = vec4(col, a);',
    '}'
  ].join('\n');

  function buildWaterGeometry() {
    var N = mx * my;
    waterPos = new Float32Array(N * 3);
    waterDep = new Float32Array(N);
    for (var j = 0; j < my; j++) {
      for (var i = 0; i < mx; i++) {
        var k = j * mx + i;
        waterPos[k * 3] = meshX[i];
        waterPos[k * 3 + 1] = meshElev[k];
        waterPos[k * 3 + 2] = meshZ[j];
      }
    }
    var idx = new Uint16Array((mx - 1) * (my - 1) * 6), n = 0;
    for (j = 0; j < my - 1; j++) {
      for (i = 0; i < mx - 1; i++) {
        var a = j * mx + i, b = a + 1, c = a + mx, d = c + 1;
        idx[n++] = a; idx[n++] = c; idx[n++] = b;
        idx[n++] = b; idx[n++] = c; idx[n++] = d;
      }
    }
    var g = new THREE.BufferGeometry();
    waterPosAttr = new THREE.BufferAttribute(waterPos, 3);
    waterDepAttr = new THREE.BufferAttribute(waterDep, 1);
    waterPosAttr.setUsage(THREE.DynamicDrawUsage);
    waterDepAttr.setUsage(THREE.DynamicDrawUsage);
    g.setAttribute('position', waterPosAttr);
    g.setAttribute('depth', waterDepAttr);
    g.setIndex(new THREE.BufferAttribute(idx, 1));
    g.boundingSphere = new THREE.Sphere(new THREE.Vector3(WORLD_W / 2, 80, WORLD_H / 2), 3000);
    return g;
  }

  function updateWater() {
    var h = S.h, i, j, mi, mj, k;
    if (ms === 1) {
      for (mj = 0; mj < my; mj++) {
        var row = (mj + 1) * SW + 1, base = mj * mx;
        for (mi = 0; mi < mx; mi++) {
          k = base + mi;
          var hh = h[row + mi];
          waterDep[k] = hh;
          waterPos[k * 3 + 1] = meshElev[k] + hh * exag + WATER_LIFT;
        }
      }
    } else {
      var inv = 1 / (ms * ms);
      for (mj = 0; mj < my; mj++) {
        var base2 = mj * mx, j0 = mj * ms;
        for (mi = 0; mi < mx; mi++) {
          var s = 0, i0 = mi * ms;
          for (j = 0; j < ms; j++) {
            var r = (j0 + j + 1) * SW + 1 + i0;
            for (i = 0; i < ms; i++) s += h[r + i];
          }
          k = base2 + mi;
          var hh2 = s * inv;
          waterDep[k] = hh2;
          waterPos[k * 3 + 1] = meshElev[k] + hh2 * exag + WATER_LIFT;
        }
      }
    }
    waterPosAttr.needsUpdate = true;
    waterDepAttr.needsUpdate = true;
  }

  /* ======================================================================
   *  scene assembly
   * ==================================================================== */
  function buildScene() {
    scene = new THREE.Scene();
    scene.background = new THREE.Color(0x0d141c);
    cam = new THREE.PerspectiveCamera(45, 1, 8, 24000);
    ray = new THREE.Raycaster();

    scene.add(new THREE.HemisphereLight(0xdfeaf7, 0x2a3330, 0.9));
    var sun = new THREE.DirectionalLight(0xfff3e0, 0.95);
    sun.position.set(-900, 1400, -700);
    scene.add(sun);
    var fill = new THREE.DirectionalLight(0x9fc4e8, 0.32);
    fill.position.set(1100, 700, 1300);
    scene.add(fill);

    terrainMesh = new THREE.Mesh(buildTerrainGeometry(),
      new THREE.MeshLambertMaterial({ vertexColors: true }));
    scene.add(terrainMesh);

    var bg = buildingsGeometry();
    if (bg) {
      buildingMesh = new THREE.Mesh(bg, new THREE.MeshLambertMaterial({
        vertexColors: true, side: THREE.DoubleSide, flatShading: true
      }));
      scene.add(buildingMesh);
    }

    waterGeom = buildWaterGeometry();
    waterMesh = new THREE.Mesh(waterGeom, new THREE.ShaderMaterial({
      uniforms: { uTime: uTime, uHmax: { value: 1.2 }, uHmin: { value: H_MIN } },
      vertexShader: WATER_VS,
      fragmentShader: WATER_FS,
      transparent: true, depthWrite: false, side: THREE.DoubleSide
    }));
    waterMesh.frustumCulled = false;
    waterMesh.renderOrder = 2;
    scene.add(waterMesh);

    buildTrees();
    buildPipes();
    buildSegments();
    buildLabels();

    if (window.CAMPUS_DATA && CAMPUS_DATA.outline) {
      var ol = CAMPUS_DATA.outline, pts = [];
      for (var i = 0; i < ol.length; i++) {
        var x = ol[i][0] * 5.0, z = ol[i][1] * 5.0;
        pts.push(new THREE.Vector3(x, sampleElev(x, z) + 2.0, z));
      }
      var lg = new THREE.BufferGeometry().setFromPoints(pts);
      outlineLine = new THREE.Line(lg, new THREE.LineDashedMaterial({
        color: 0x6fb6e8, dashSize: 26, gapSize: 18, transparent: true, opacity: 0.6
      }));
      outlineLine.computeLineDistances();
      scene.add(outlineLine);
    }
  }

  function resize() {
    var w = canvas.clientWidth || window.innerWidth;
    var h = canvas.clientHeight || window.innerHeight;
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));
    renderer.setSize(w, h, false);
    cam.aspect = w / Math.max(1, h);
    cam.updateProjectionMatrix();
  }

  /* ======================================================================
   *  solver wiring
   * ==================================================================== */
  function makeSolver(factor) {
    modeFactor = factor;
    var G = CampusData.build(factor);
    nx = G.nx; ny = G.ny; dx = G.dx;
    ms = Math.max(1, Math.round(MESH_STEP / dx));
    S = new CampusSolver(G.z, G.bl, nx, ny, dx);
    SW = S.W;
    return S;
  }

  /* ======================================================================
   *  UI
   * ==================================================================== */
  function fmtTime(t) {
    var m = Math.floor(t / 60), s = Math.floor(t % 60);
    return (m < 10 ? '0' : '') + m + ':' + (s < 10 ? '0' : '') + s;
  }
  function updateSegPanel() {
    var nm = $('bnd-name'), qIn = $('bnd-q'), qv = $('bnd-qv'), tg = $('bnd-toggle');
    if (!nm) return;
    if (selSeg < 0) {
      nm.textContent = '未选中（点场景中的边界段）';
      qIn.disabled = true; tg.disabled = true;
      qv.textContent = '—';
      tg.textContent = '未选中';
      tg.className = '';
    } else {
      var s = segs[selSeg];
      nm.textContent = s.name + ' · ' + s.cells.length + ' 格';
      qIn.disabled = false; tg.disabled = false;
      qIn.value = s.q; qv.textContent = s.q.toFixed(1) + ' m³/s';
      tg.textContent = s.on ? '⏹ 关闭注水' : '▶ 开启注水';
      tg.className = s.on ? 'primary' : '';
    }
    var tot = 0, nOn = 0;
    for (var i = 0; i < segs.length; i++) if (segs[i].on) { tot += Math.min(segs[i].q, Q_MAX); nOn++; }
    $('bnd-total').textContent = tot.toFixed(1) + ' m³/s（' + nOn + ' 段）';
  }
  function updateBldPanel() {
    var el = $('sel-info');
    if (!el) return;
    if (selBld < 0 || !SCENE) { el.textContent = ''; el.style.display = 'none'; return; }
    var b = SCENE.buildings[selBld];
    var fn = FACADE_NAME[b.f] || '建筑';
    el.style.display = 'block';
    el.innerHTML = '<b>' + (b.n || '未命名建筑') + '</b> · ' + fn + ' · 高 ' + b.h.toFixed(0) +
      ' m<br>周边示意排水路径已高亮（仅示意，非实测管网）';
  }

  /* ---------------- adaptive colour scale + legend ---------------- */
  function fmtDepth(h) {
    if (h < 0.995) {
      var cm = h * 100;
      if (cm < 9.95) return Math.round(cm) + ' cm';
      return Math.round(cm) + ' cm';
    }
    return (Math.round(h * 10) / 10).toFixed(1) + ' m';
  }
  function depthAtFrac(f) {          // inverse of the shader's log compression
    return 0.02 * (Math.pow(1 + hScale / 0.02, f) - 1);
  }
  function updateLegend() {
    var box = $('legend-ticks');
    if (!box) return;
    var vals = [0, depthAtFrac(0.25), depthAtFrac(0.5), depthAtFrac(0.75), hScale];
    var out = [];
    for (var i = 0; i < vals.length; i++) {
      out.push('<span>' + (i === 4 ? '≥ ' : '') + fmtDepth(vals[i]) + '</span>');
    }
    box.innerHTML = out.join('');
  }
  function snapHScale() {
    hScaleTarget = Math.max(0.8, Math.min(8.0, S.maxH * 1.05));
    hScale = hScaleTarget;
    if (waterMesh) waterMesh.material.uniforms.uHmax.value = hScale;
    updateLegend();
  }
  function updateHScale() {
    hScaleTarget = Math.max(0.8, Math.min(8.0, S.maxH * 1.05));   // capped so shallow detail survives
    var d = hScaleTarget - hScale;
    if (Math.abs(d) > hScale * 0.02) {
      hScale += d * 0.18;                       // smooth, no colour flicker
      if (waterMesh) waterMesh.material.uniforms.uHmax.value = hScale;
      updateLegend();
    } else if (waterMesh && waterMesh.material.uniforms.uHmax.value !== hScale) {
      waterMesh.material.uniforms.uHmax.value = hScale;
      updateLegend();
    }
  }
  /* ---------------- place-name labels (DOM overlay) ---------------- */
  var labels = [];
  function buildLabels() {
    var box = $('labels');
    if (!box || !SCENE) return;
    box.innerHTML = '';
    labels = [];
    var cands = [], i, k;
    for (i = 0; i < SCENE.buildings.length; i++) {
      var b = SCENE.buildings[i];
      if (!b.n || b.p.length < 3) continue;
      var a = 0, cx = 0, cz = 0;
      for (k = 0; k < b.p.length; k++) {
        var q = b.p[(k + 1) % b.p.length];
        a += b.p[k][0] * q[1] - q[0] * b.p[k][1];
        cx += b.p[k][0]; cz += b.p[k][1];
      }
      cx /= b.p.length; cz /= b.p.length;
      cands.push({ n: b.n, score: Math.abs(a) / 2 + b.h * 60, x: cx, z: cz, h: b.h });
    }
    cands.sort(function (u, v) { return v.score - u.score; });
    var max = IS_MOBILE ? 8 : 16;
    for (i = 0; i < Math.min(max, cands.length); i++) {
      var c = cands[i];
      var el = document.createElement('div');
      el.className = 'placelbl';
      el.textContent = c.n;
      box.appendChild(el);
      labels.push({ el: el, pos: new THREE.Vector3(c.x, sampleElev(c.x, c.z) + c.h + 14, c.z) });
    }
  }

  var _pv = null;
  function updateLabels() {
    if (!labels.length) return;
    if (!_pv) _pv = new THREE.Vector3();
    var rect = canvas.getBoundingClientRect();
    var w = rect.width, h = rect.height;
    for (var i = 0; i < labels.length; i++) {
      var L = labels[i];
      _pv.copy(L.pos).project(cam);
      var px = (_pv.x * 0.5 + 0.5) * w, py = (-_pv.y * 0.5 + 0.5) * h;
      var vis = _pv.z < 1 && px > 8 && px < w - 8 && py > 8 && py < h - 8 &&
                view.dist < 3400;
      if (!vis) { L.el.style.display = 'none'; continue; }
      L.el.style.display = 'block';
      L.el.style.transform = 'translate(-50%,-50%) translate(' +
        px.toFixed(1) + 'px,' + py.toFixed(1) + 'px)';
    }
  }

  /* ---------------- compass (top-right) ---------------- */
  var _n0 = new THREE.Vector3(), _n1 = new THREE.Vector3(), _ndir = new THREE.Vector3();
  function updateCompass() {
    var el = $('needle');
    if (!el) return;
    _ndir.set(0, 0, -1).transformDirection(cam.matrixWorldInverse);   // world north in camera space
    var deg = Math.atan2(_ndir.x, _ndir.y) * 180 / Math.PI;
    el.style.transform = 'rotate(' + deg.toFixed(1) + 'deg)';
  }

  function updateReadout() {
    $('r-max').textContent = S.maxH.toFixed(3) + ' m';
    $('r-time').textContent = fmtTime(S.t);
    $('r-wet').textContent = (100 * S.wetCells / (nx * ny)).toFixed(1) + ' %';
    $('r-grid').textContent = nx + '×' + ny + ' @' + dx + ' m';
    $('r-dt').textContent = S.lastDt.toFixed(3) + ' s';
    $('r-fps').textContent = fps > 0 ? fps.toFixed(0) + ' fps' : '—';

    var stored = S.storedVolume();
    var err = S.volRain + S.volSrc - S.volLoss - stored - S.volOut - S.volClip;
    var input = S.volRain + S.volSrc;
    if ($('r-srcv')) $('r-srcv').textContent = S.volSrc.toFixed(0) + ' m³';
    if ($('r-bud')) {
      $('r-bud').textContent = stored.toFixed(0) + ' / ' + S.volOut.toFixed(0) +
        ' / ' + S.volLoss.toFixed(0) + ' m³';
    }
    if ($('r-closure')) {
      $('r-closure').textContent = err.toFixed(3) + ' m³' +
        (input > 1 ? ' (' + (100 * Math.abs(err) / input).toFixed(4) + '%)' : '');
    }
    $('r-diag').textContent = '求解 ' + (msPerStep ? msPerStep.toFixed(1) : '—') + ' ms/步 · ' +
      lastSteps + ' 步/帧 · 水面网格 ' + mx + '×' + my + ' (' + (dx * ms) + ' m) · NaN ' +
      S.nanCount + (window.__bench ? ' · ' + window.__bench : '');
  }

  function setPlaying(v) {
    playing = v;
    $('btn-play').textContent = v ? '⏸ 暂停' : '▶ 继续';
  }

  function wire() {
    var rIn = $('rain'), lIn = $('loss'), eIn = $('exag');
    rIn.value = S.rain; lIn.value = S.loss; eIn.value = exag;
    $('rain-v').textContent = S.rain.toFixed(0) + ' mm/h';
    $('loss-v').textContent = S.loss.toFixed(0) + ' mm/h';
    $('exag-v').textContent = '×' + exag.toFixed(0);

    function setRain(v) {
      S.rain = Math.max(0, Math.min(RAIN_MAX, v));
      rIn.value = Math.min(S.rain, parseFloat(rIn.max) || 1000);
      $('rain-v').textContent = S.rain.toFixed(0) + ' mm/h';
      markChip('rain-chips', S.rain);
    }
    rIn.addEventListener('input', function () { setRain(parseFloat(rIn.value)); });
    function markChip(boxId, v) {
      var box = $(boxId);
      if (!box) return;
      var bs = box.querySelectorAll('button');
      for (var i = 0; i < bs.length; i++) {
        bs[i].className = (Math.abs(parseFloat(bs[i].dataset.v) - v) < 1e-6) ? 'on' : '';
      }
    }
    lIn.addEventListener('input', function () {
      S.loss = parseFloat(lIn.value);
      $('loss-v').textContent = S.loss.toFixed(0) + ' mm/h';
    });
    eIn.addEventListener('input', function () {
      exag = parseFloat(eIn.value);
      $('exag-v').textContent = '×' + exag.toFixed(0);
      dirty = true;
    });

    $('btn-play').addEventListener('click', function () { setPlaying(!playing); });
    $('btn-reset').addEventListener('click', function () {
      S.rain = parseFloat(rIn.value); S.loss = parseFloat(lIn.value);
      S.reset(); applySources();
      lastSteps = 0; msPerStep = 0; dirty = true;
      snapHScale(); updateWater(); updateReadout();
    });
    $('btn-view').addEventListener('click', function () { resetView(); });

    /* --- boundary inflow --- */
    function setSegQ(v) {
      if (selSeg < 0) return;
      segs[selSeg].q = Math.max(0, Math.min(Q_MAX, v));
      $('bnd-q').value = segs[selSeg].q;
      $('bnd-qv').textContent = segs[selSeg].q.toFixed(0) + ' m³/s';
      markChip('bnd-chips', segs[selSeg].q);
      applySources(); updateSegPanel();
    }
    $('bnd-q').addEventListener('input', function () { setSegQ(parseFloat(this.value)); });
    $('bnd-toggle').addEventListener('click', function () {
      if (selSeg < 0) return;
      segs[selSeg].on = !segs[selSeg].on;
      applySources(); paintSegments(); updateSegPanel();
    });
    $('bnd-clear').addEventListener('click', function () {
      for (var i = 0; i < segs.length; i++) segs[i].on = false;
      applySources(); paintSegments(); updateSegPanel();
    });

    /* --- display toggles --- */
    var pc = $('chk-pipes'), tc = $('chk-trees');
    pc.checked = true; tc.checked = true;
    pc.addEventListener('change', function () {
      if (pipesLine) pipesLine.visible = pc.checked;
      if (pipeHi) pipeHi.visible = pc.checked && selBld >= 0 && !!pipeRange[selBld];
    });
    tc.addEventListener('change', function () {
      if (treeTrunk) treeTrunk.visible = tc.checked;
      if (treeCanopy) treeCanopy.visible = tc.checked;
    });

    /* --- panel collapse (keeps the map visible on phones) --- */
    var pb = $('panel-toggle');
    if (pb) pb.addEventListener('click', function () {
      var mini = $('panel').classList.toggle('mini');
      pb.textContent = mini ? '展开控制 ▴' : '收起控制 ▾';
    });

    /* --- solver grid mode --- */
    var b10 = $('m10'), b5 = $('m5');
    if (IS_MOBILE) { b5.disabled = true; b5.title = '5 m 求解网格仅供桌面端'; }
    function choose(factor) {
      if (IS_MOBILE && factor === 1) return;
      var rain = S.rain, loss = S.loss, wasPlaying = playing;
      var keep = segs.map(function (s) { return { on: s.on, q: s.q }; });
      var keepSel = selSeg;
      makeSolver(factor);
      S.rain = rain; S.loss = loss;
      rebuildSegments(keep, keepSel);
      b10.className = factor === 2 ? 'on' : '';
      b5.className = factor === 1 ? 'on' : '';
      lastSteps = 0; msPerStep = 0; dirty = true;
      updateWater(); updateReadout();
      setPlaying(wasPlaying);
    }
    b10.addEventListener('click', function () { choose(2); });
    b5.addEventListener('click', function () { choose(1); });
    b10.className = 'on';

    document.querySelectorAll('#rain-chips button').forEach(function (b) {
      b.addEventListener('click', function () { setRain(parseFloat(b.dataset.v)); });
    });
    document.querySelectorAll('#bnd-chips button').forEach(function (b) {
      b.addEventListener('click', function () { setSegQ(parseFloat(b.dataset.v)); });
    });
    window.__markChips = function () {
      markChip('rain-chips', S.rain);
      if (selSeg >= 0) markChip('bnd-chips', segs[selSeg].q);
    };
    window.__markChips();

    updateSegPanel();
  }

  /* rebuild segment geometry + cells after a grid change, keeping state */
  function rebuildSegments(keep, keepSel) {
    buildSegments();
    if (keep) {
      for (var i = 0; i < segs.length && i < keep.length; i++) {
        segs[i].on = keep[i].on; segs[i].q = keep[i].q;
      }
    }
    selSeg = (keepSel !== undefined) ? keepSel : -1;
    applySources(); paintSegments(); updateSegPanel();
  }

  /* ======================================================================
   *  main loop
   * ==================================================================== */
  function frame(ts) {
    requestAnimationFrame(frame);
    var now = (ts === undefined ? performance.now() : ts);
    if (fpsT) {
      fpsAcc += now - fpsT; fpsN++;
      if (fpsN >= 20) { fps = 1000 / (fpsAcc / fpsN); fpsAcc = 0; fpsN = 0; }
    }
    fpsT = now;
    uTime.value = now / 1000;

    if (playing) {
      var r = S.advance(simPerFrame, solverBudgetMs);
      lastSteps = r.steps;
      if (r.steps > 0) { msPerStep = r.ms / r.steps; dirty = true; }
      if (S.t >= 7200) setPlaying(false);      // 2 h hard cap
    }
    if (dirty) { updateWater(); dirty = false; }
    updateHScale();

    applyView();
    renderer.render(scene, cam);
    updateLabels();
    updateCompass();
    if (++frameNo % 3 === 0) updateReadout();
  }

  /* ======================================================================
   *  boot
   * ==================================================================== */
  function unpackBits(b64, n) {
    var bin = atob(b64), len = bin.length, bytes = new Uint8Array(len);
    for (var i = 0; i < len; i++) bytes[i] = bin.charCodeAt(i);
    var out = new Uint8Array(n);
    for (i = 0; i < n; i++) out[i] = (bytes[i >> 3] >> (i & 7)) & 1;
    return out;
  }

  function boot() {
    canvas = $('gl');

    var G10 = CampusData.build(2);
    mx = G10.nx; my = G10.ny;
    visDx = MESH_STEP;
    meshX = new Float32Array(mx);
    meshZ = new Float32Array(my);
    meshElev = new Float32Array(mx * my);
    var i, j;
    for (i = 0; i < mx; i++) meshX[i] = (i + 0.5) * MESH_STEP;
    for (j = 0; j < my; j++) meshZ[j] = (j + 0.5) * MESH_STEP;
    for (j = 0; j < my; j++) {
      for (i = 0; i < mx; i++) meshElev[j * mx + i] = G10.z[j * mx + i];
    }

    if (window.CAMPUS_SCENE) {
      SCENE = window.CAMPUS_SCENE;
      pavedMask = unpackBits(SCENE.pavedB64, mx * my);
      waterMask = unpackBits(SCENE.waterB64, mx * my);
    }

    renderer = new THREE.WebGLRenderer({ canvas: canvas, antialias: !IS_MOBILE, alpha: false });
    renderer.setClearColor(0x0d141c, 1);
    renderer.setPixelRatio(Math.min(window.devicePixelRatio || 1, 2));

    makeSolver(P.mode === '5' && !IS_MOBILE ? 1 : 2);
    S.rain = Math.min(RAIN_MAX, pnum('rain', 60));
    S.loss = Math.min(400, pnum('loss', 8));
    exag = pnum('exag', 1);

    buildScene();
    resize();
    resetView();
    if (P.dist) { view.dist = pnum('dist', view.dist); clampView(); }
    if (P.azim !== undefined) { view.azim = pnum('azim', view.azim); clampView(); }
    if (P.polar !== undefined) { view.polar = pnum('polar', view.polar); clampView(); }
    if (P.tx !== undefined) { view.target.x = pnum('tx', view.target.x); }
    if (P.tz !== undefined) { view.target.z = pnum('tz', view.target.z); }

    // URL: preselect / enable boundary segments  (?q=segIdx:Q,segIdx:Q)
    if (P.q) {
      var parts = String(P.q).split(',');
      for (var pi = 0; pi < parts.length; pi++) {
        var ab = parts[pi].split(':');
        var si = parseInt(ab[0], 10);
        if (si >= 0 && si < segs.length) {
          segs[si].q = Math.min(Q_MAX, parseFloat(ab[1]) || segs[si].q);
          segs[si].on = true;
        }
        if (pi === 0) selSeg = si;
      }
      applySources(); paintSegments(); updateSegPanel();
    }
    if (P.run) {
      var target = Math.min(pnum('run', 0), 7200);
      S.advance(target, 1e9);
      S.refreshStats();
      snapHScale();
    }
    playing = P.run ? (P.pause === '0') : (P.pause !== '1');

    wire();
    installControls();
    window.addEventListener('resize', resize);
    if (window.ResizeObserver) { new ResizeObserver(resize).observe(canvas); }

    if (P.pipes === '0' && $('chk-pipes')) {
      $('chk-pipes').checked = false;
      if (pipesLine) pipesLine.visible = false;
      if (pipeHi) pipeHi.visible = false;
    }

    updateWater();
    updateHScale(); updateLegend();
    if (window.__markChips) window.__markChips();
    applyView();
    renderer.render(scene, cam);

    if (P.bench) {
      var t0 = performance.now();
      for (var b = 0; b < 30; b++) { updateWater(); renderer.render(scene, cam); }
      var dtR = (performance.now() - t0) / 30;
      var t1 = performance.now();
      for (var c2 = 0; c2 < 20; c2++) S.step(S.cflDt());
      var dtS = (performance.now() - t1) / 20;
      window.__bench = 'bench 渲染 ' + dtR.toFixed(1) + ' ms/帧 · 求解 ' + dtS.toFixed(1) + ' ms/步';
    }

    updateReadout();
    $('rain').value = Math.min(S.rain, 1000); $('loss').value = Math.min(S.loss, 200);
    $('rain-v').textContent = S.rain.toFixed(0) + ' mm/h';
    $('loss-v').textContent = S.loss.toFixed(0) + ' mm/h';
    setPlaying(playing);

    window.__campus3d = {
      scene: scene, cam: cam, renderer: renderer, view: view, solver: S,
      canvas: canvas, mx: mx, my: my, meshX: meshX, meshZ: meshZ,
      meshElev: meshElev, waterPos: waterPos, waterDep: waterDep,
      applyView: applyView, updateWater: updateWater, clock: uTime,
      segs: segs, selectSegment: selectSegment, selectBuilding: selectBuilding,
      applySources: applySources, pickSegment: pickSegment, pickBuilding: pickBuilding,
      pipesLine: function () { return pipesLine; }, pipeHi: function () { return pipeHi; },
      buildings: function () { return SCENE ? SCENE.buildings : []; },
      triBuilding: function () { return triBuilding; },
      treeCount: function () { return treeTrunk ? treeTrunk.count : 0; }
    };

    requestAnimationFrame(frame);
  }

  if (document.readyState === 'loading') {
    document.addEventListener('DOMContentLoaded', boot);
  } else { boot(); }

})();
