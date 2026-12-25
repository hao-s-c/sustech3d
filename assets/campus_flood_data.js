/* ============================================================================
 *  campus_flood_data.js -- decode the packed campus DEM + building mask
 *  (no fetch(), works from file:// as well as http://)
 * ========================================================================== */
(function (global) {
  'use strict';

  function b64ToBytes(b64) {
    var bin = atob(b64), n = bin.length, out = new Uint8Array(n);
    for (var i = 0; i < n; i++) out[i] = bin.charCodeAt(i);
    return out;
  }

  var cache = null;

  function load() {
    if (cache) return cache;
    var D = global.CAMPUS_DATA;
    if (!D) throw new Error('CAMPUS_DATA not loaded');
    var meta = D.meta, n = meta.nx * meta.ny;

    var eb = b64ToBytes(D.elevB64);
    var elev = new Float32Array(n);
    for (var i = 0; i < n; i++) {                 // int16 little endian, decimetres
      var v = eb[2 * i] | (eb[2 * i + 1] << 8);
      if (v > 32767) v -= 65536;
      elev[i] = v / 10.0;
    }

    var mb = b64ToBytes(D.maskB64);
    var mask = new Uint8Array(n);
    for (var c = 0; c < n; c++) mask[c] = (mb[c >> 3] >> (c & 7)) & 1;

    cache = { meta: meta, elev5: elev, mask5: mask, outline: D.outline };
    return cache;
  }

  /* factor 2 -> 10 m grid (2x2 average of elev, OR of building mask)
     factor 1 ->  5 m grid (native master grid)                          */
  function build(factor) {
    var d = load(), n = d.meta.nx * d.meta.ny;
    if (factor === 1) {
      return {
        nx: d.meta.nx, ny: d.meta.ny, dx: d.meta.dx,
        z: d.elev5.slice(), bl: d.mask5.slice(),
        meta: d.meta, outline: d.outline, srcDx: d.meta.dx
      };
    }
    var nx = d.meta.nx / factor, ny = d.meta.ny / factor;
    var z = new Float32Array(nx * ny), bl = new Uint8Array(nx * ny);
    var w0 = d.meta.nx, cnt = factor * factor;
    for (var j = 0; j < ny; j++) {
      for (var i = 0; i < nx; i++) {
        var s = 0, b = 0;
        for (var jj = 0; jj < factor; jj++) {
          var base = (j * factor + jj) * w0 + i * factor;
          for (var ii = 0; ii < factor; ii++) {
            s += d.elev5[base + ii];
            if (d.mask5[base + ii]) b = 1;
          }
        }
        z[j * nx + i] = s / cnt;
        bl[j * nx + i] = b;
      }
    }
    return {
      nx: nx, ny: ny, dx: d.meta.dx * factor,
      z: z, bl: bl, meta: d.meta, outline: d.outline, srcDx: d.meta.dx
    };
  }

  global.CampusData = { load: load, build: build };

})(typeof window !== 'undefined' ? window : this);
