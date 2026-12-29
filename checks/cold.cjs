'use strict';
// Propose the witness on stdout. All inequality checks belong to the separate
// directed-rounding replay. This search uses ordinary floating-point functions.
const grid = {
  'as': [
    0,      0.003, 0.005,  0.007, 0.0085, 0.01,  0.0115, 0.013, 0.0145, 0.016,
    0.0175, 0.019, 0.0205, 0.022, 0.0235, 0.025, 0.0265, 0.028, 0.03,   0.032,
    0.034,  0.036, 0.038,  0.04,  0.042,  0.045, 0.055,  0.07,  0.095,  0.15
  ],
  'rs': [
    0.027,    0.028485, 0.030052, 0.031705, 0.033448, 0.035288, 0.037229, 0.039276, 0.041437,
    0.043716, 0.04612,  0.048656, 0.051333, 0.054156, 0.057134, 0.060277, 0.063592, 0.06709,
    0.07078,  0.074672, 0.078779, 0.083112, 0.087683, 0.092506, 0.097594, 0.10296,  0.10862,
    0.1146,   0.1209,   0.12755,  0.13457,  0.14197,  0.14978,  0.15,     0.15801,  0.1667,
    0.17587,  0.18555,  0.19575,  0.20652,  0.21788,  0.22986,  0.2425,   0.25584,  0.26991,
    0.28476,  0.30042,  0.31694,  0.33437,  0.35276,  0.37216,  0.39263,  0.41423,  0.43701,
    0.46105,  0.4864,   0.5,      0.51316,  0.54138,  0.57115,  0.60257,  0.63571,  0.66,
    0.67067,  0.68,     0.69,     0.7,      0.70756,  0.72,     0.74,     0.74648,  0.75,
    0.76,     0.78753,  0.8,      0.83085,  0.85,     0.87654,  0.92475,  0.97562,  1,
    1.0293,   1.0859,   1.1456,   1.2086,   1.2751,   1.3452,   1.4192,   1.4973,   1.5,
    1.5796,   1.6665,   1.7581,   1.8548,   1.9569,   2
  ],
  'bs': [0.68, 0.78, 0.95, 1.3, 1.8, Infinity]
};
const makeGaussian = ({as, bs, rs}) => {
  const {min, max, sqrt, exp, cos, sin, log, hypot, atan2, round} = Math;
  // All grid positions in the witness are ultimately rounded to units of 1e-8.
  let edges = new Set([.0088, 20, ...as, ...rs, ...bs.slice(0, -1)]);
  for (let r = .0088; r < 20; r = round(r * 1.0143e8) / 1e8) edges.add(r);
  let grid = Array.from(edges).filter(z => z >= .0088).sort((a, b) => a - b),
      N = grid.length - 1;
  let bw = [], dd = [], z0 = [], weights = [], iw = [], lim = 34.3338671884;
  for (let j = 0; j < N; j++) {
    let l = grid[j], r = grid[j + 1], d = r - l;
    bw[j] = d / r;
    dd[j] = d * d / (l * r);
    z0[j] = 13 * d;
  }
  let cache = new Map(), tmp = new Float64Array(N), D = new Float64Array(N);
  function dip(L, H, g) {
    let id = L + '-' + H + '-' + g;
    let x = cache.get(id);
    if (x) return x;
    x = new Float64Array(N);
    for (let j = 0; j < N; j++) {
      let l = grid[j], r = grid[j + 1];
      let left = l < H ? min(sqrt(1 - (1 - g) * (l / H) ** 2),
                             1 - (1 - g) * 3 * (l / H) ** 2 / (4 + 2 * (l / H) ** 3)) :
                         0;
      let right = r > L ? 1 - (1 - g) * L / r : 0;
      x[j] = max(left, right);
    }
    cache.set(id, x);
    return x;
  }
  let flat = new Float64Array(N).fill(1);
  function caps(u, v, result) {
    for (let j = 0; j < N; j++) result[j] = min(u[j], v[j]);
    return result;
  }
  for (let n = 0; n < 15; n++) {
    let x = n * .4, f = (n ? 5.2 : 2.6) * exp(4 - x * x);
    weights[n] = f * cos(4 * x);
    iw[n] = -f * sin(4 * x);
  }
  function score(v, extra = flat) {
    let cost = 0;
    for (let j = 0; j < N; j++) D[j] = z0[j] / min(1, min(v[j], extra[j]) + 1e-9);
    for (let n = 0; n <= 14; n++) {
      let x = .4 * n, ar = 1, ai = 0, br = 0, bi = 0, y = 2 / (4 + x * x),
          w = x / (4 + x * x);
      for (let j = 0; j < N; j++) {
        let d = D[j], u = -2 * d, b = x * d, R = u * u + b * b;
        let E, e, H, h, J, jj;
        let f = exp(u);
        E = f * cos(b);
        e = f * sin(b);
        H = ((1 - E) * y + e * w) / d;
        h = ((1 - E) * w - e * y) / d;
        J = ((1 - H) * y + h * w) / d;
        jj = ((1 - H) * w - h * y) / d;
        let mr = dd[j] * (ar + br), mi = dd[j] * (ai + bi), B = bw[j];
        let aa = ar + mr * J - mi * jj + B * (H * br - h * bi),
            aaa = ai + mi * J + mr * jj + B * (H * bi + h * br);
        let bb = E * br - e * bi + mr * (H - J) - mi * (h - jj) + B * (H * ar - h * ai),
            bbb = E * bi + e * br + mi * (H - J) + mr * (h - jj) + B * (H * ai + h * ar);
        ar = aa;
        ai = aaa;
        br = bb;
        bi = bbb;
      }
      let a = ar + ((ar + br) * y - (ai + bi) * w) / 260,
          b = ai + ((ai + bi) * y + (ar + br) * w) / 260, L, I;
      L = log(hypot(a, b));
      I = atan2(b, a);
      cost += weights[n] * L - iw[n] * I;
    }
    return lim - cost;
  }
  return {score, dip, grid, caps, flat, tmp};
};
const makeReal = ({rs}) => {
  const {abs, min, max, sqrt, round, ceil} = Math;
  const e = Math.exp;
  function trig(x) {
    let c = Math.cos(x), s = Math.sin(x), j = s / x;
    return [c, s, j, (c - j) / x];
  }
  function setup(l, b, v, A) {
    let L = [[l, .35]];
    for (let j = 0; j < v.length && rs[j] < b; j++) {
      let h = max(v[j] / 40, rs[j] < .15 ? .35 : .10);
      if (rs[j] <= l)
        L[0][1] = h;
      else
        L.push([rs[j], h]);
    }
    L.push([b, .10]);
    while (L[1][0] < A) L[0][1] = min(L[0][1], L.splice(1, 1)[0][1]);
    let integral = 0;
    for (let i = L.length - 1; i >= 0; i--) {
      if (i + 1 < L.length) {
        let h = L[i][1], after = 0;
        if (1.5 * L[i + 1][0] <= b) {
          after = 1;
          for (let j = i; j + 1 < L.length; j++) {
            if (1.5 * L[i][0] < L[j + 1][0] && L[j][0] < 1.5 * L[i + 1][0])
              after = min(after, L[j][1]);
          }
        }
        let gain = max(1.8 * h - .4, .2 * h + 1.2 * min(h, after));
        integral += gain * (1 / L[i][0] - 1 / L[i + 1][0]);
      }
      L[i][2] = 1.5125 / L[i][0] - integral;
    }
    return L;
  }
  function prop(L, lo, hi, A, q) {
    let l = L[0][0], u = 1, v = 0, z = 0, p = -1, worst = 1e50, bestR = 0, phi = 0, T = 0;
    for (let i = 0; i < L.length; i++) {
      let [r, h, cst] = L[i];
      phi = u - 1e-7;
      if (phi <= 0) break;
      if (r >= A) {
        let W = (z + .0002) / (z + .0002 >= 0 ? phi : u + 1e-7);
        T = 1 / L[0][1] + max(l * W, A * W);
        T = T * (1 + 1e-8) + 1e-8;
        let H = min(cst / lo < 30 ? e(cst / lo) : Infinity,
                    hi * r <= 1.199999999 ? (3.23 / (lo * r)) ** 2 : Infinity) /
            (lo * r * phi) ** 2 * (1 + 1e-8);
        let x = hi * A, S = q + H * x * x / 2,
            Q = T * T + H * (S + sqrt(x * x * T * T + S * S));
        if (Q < worst) {
          worst = Q;
          bestR = r
        }
      }
      if (i + 1 == L.length) return [worst * (1 + 1e-8), bestR, phi, T];
      let R = L[i + 1][0], d = hi * (R - r) / h;
      if (d > 2.8) break;
      let [c, s, j, w] = trig(d);
      let t = r / R, m = 1 - t, M11 = t * c + m * j, M12 = t * s, M21 = -M12 + m * m * w,
          M22 = t * (c - m * j);
      let U = M11 * u + M12 * v;
      v = M21 * u + M22 * v;
      u = U;
      if (!i) {
        z = -c / (h * R);
        p = s / (h * R) - z * h / (hi * R)
      } else {
        let Z = M11 * z + M12 * p;
        p = M21 * z + M22 * p;
        z = Z
      }
    }
    return [worst * (1 + 1e-8), bestR, 0, 0];
  }
  let bins = [];
  for (let j = 1; j <= 3200; j++) {
    let k = j / 100, p = (j - 1) / 100, k2 = k * k, p2 = p * p;
    bins.push([
      k, p, p ** 3 / (e(k) - 1), p ? k ** 3 / (e(p) - 1) : k * k, p2 * (1 + p2 / 50),
      k2 * (1 + k2 / 50)
    ]);
  }
  function gain(l, A, c0, c2) {
    let G = 0;
    for (let [k, p, low, high, mn, mx] of bins) {
      let xx = k * A + 1e-12, Y = xx <= 1.1 ? min(1.95, 2.1 - 2.4 * xx) : -xx;
      let F = (Y >= 0 ? p : k) * Y, M = c0 + c2 * mx;
      let g = F / (1 - l * F) - A * M;
      G += g >= 0 ? g * low / (1 + A * A * M) : g * high / (1 + l * l * (c0 + c2 * mn));
    }
    return G * .01 * 15 / 3.141592653589793 ** 4 - .00011;
  }
  function cert(row, B, ratio = 1.01, qs = .193) {
    let [id, l, A, b, v] = row, L = setup(l, b, v, A),
                      q = l ? min(qs, (.00876 / l) ** 2) : qs;
    let k0 = 0.20 / b, profile = [];
    let [w, r, p, T] = prop(L, k0, k0, A, q);
    if (!p) throw Error('phi');
    let coeff = .98 / (p ** 3 * b ** 4), lambda = T * k0 * A + 2 * q;
    for (let k = k0; k < 26;) {
      let hi = min(26, round(k * ratio * 1e11) / 1e11), [Z, R] = prop(L, k, hi, A, q);
      profile.push([hi * hi * Z, k * k * (1 + k * k / 50)]);
      k = hi;
    }
    let candidates = [];
    for (let j = 0; j < 90; j++) {
      let c2 = .5 + j * .175, c0 = (T * k0) ** 2;
      for (let [a, m] of profile) c0 = max(c0, a - m * c2);
      c0 = ceil(c0 * 10) / 10 + .1;
      c2 += .005;
      let sch = gain(l, A, c0, c2), margin = sch - coeff - .0015;
      candidates.push({
        margin,
        l,
        A,
        b,
        B,
        coeff,
        p,
        lambda,
        c2,
        c0,
        sch,
        area: A * A * c2,
        n: profile.length
      });
    }
    return candidates.sort((a, b) => b.margin - a.margin)[0];
  }
  return {cert};
};

const {score, dip, grid: edges, caps, flat, tmp} = makeGaussian(grid);
const {cert} = makeReal(grid);
const {as, rs, bs} = grid;
const print = values => console.log(values.join(' '));
const target = .08, ratio = 1.006;
for (const arr of [as, bs, rs, edges]) {
  print([arr.length, ...arr.map(v => isFinite(v) ? Math.round(v * 1e8) : -1)]);
}
for (let i = 1; i < bs.length; i++) {
  const b = bs[i - 1], B = bs[i], outer = isFinite(B) ? dip(b, B, .10) : flat;
  for (let j = 1; j < as.length; j++) {
    const l = as [j - 1], A = as [j], combo = caps(l ? dip(l, A, .35) : flat, outer, tmp);
    if (score(combo) > target) {
      print([-1]);
      continue
    }
    const levels = [];
    for (let k = 0; k < rs.length - 1 && rs[k] < B; k++) {
      let m = rs[k] < .15 ? 14 : 3, M = 40;
      while (m + 1 < M) {
        const test = (m + M) >> 1;
        if (score(combo, dip(rs[k], rs[k + 1], test / 40)) > target)
          m = test;
        else
          M = test;
      }
      levels.push(m);
    }
    const cut = levels.findIndex((v, k) => rs[k] >= .15 && v < 4);
    const b0 = Math.max(b, cut < 0 ? 2 : rs[cut]);
    if (b0 >= B) {
      // Only the absence of an outer crossing is needed on these slabs.
      print([levels.length, ...levels.map((_, k) => rs[k] < .15 ? 14 : 4), 0, 0]);
    } else {
      const opt = cert([j - 1, l, A, b0, levels], B, ratio, .193);
      print([levels.length, ...levels, Math.round(opt.c0 * 1000), Math.round(opt.c2 * 1000)]);
    }
  }
}