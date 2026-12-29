// Spherical first variations about the full RN exterior at fixed tau.
// Differentiate the wave ODEs, then check against finite smooth releases
// integrated with the nonlinear solver. All outputs are floating point.
#include "scattering.hpp"
#include <map>

namespace {

struct Inner {
  State y, tangent; // derivative in log(delta) at fixed tau
  Inner operator+(const Inner &b) const {
    return {y + b.y, tangent + b.tangent};
  }
  Inner operator*(Real h) const { return {y * h, tangent * h}; }
};

struct Outer {
  Outgoing y, mass, charge; // derivatives in mu,nu of f=1-mu/r+nu/r^2
  Outer operator+(const Outer &b) const {
    return {y + b.y, mass + b.mass, charge + b.charge};
  }
  Outer operator*(Real h) const { return {y * h, mass * h, charge * h}; }
};

template <class T, class Function>
T step(T y, Real x, Real h, Function derivative) {
  T a = derivative(x, y);
  T b = derivative(x + h / 2, y + a * (h / 2));
  T c = derivative(x + h / 2, y + b * (h / 2));
  T d = derivative(x + h, y + c * h);
  return y + (a + (b + c) * 2. + d) * (h / 6);
}

// Differentiate the 1/z series at fixed z=w*r for both parameters.
Outer boundary(Real w, Real z, Real mu, Real nu) {
  const Real a = mu * w, c = nu * w * w, f = 1 - a / z + c / (z * z);
  auto tangent = [&](Real da, Real dc) {
    std::array<Complex, 25> b{}, db{};
    b[0] = 1;
    Complex m = 0, dm = 0, t = 0, dt = 0;
    for (int j = 2; j < int(b.size()); ++j) {
      auto advance = [&](auto &coeff, Real p, Real q, Real r) {
        return (p * j * (j - 1) * coeff[j - 1] -
                q * (j - 1) * (j - 1) * coeff[j - 2] +
                (j >= 3 ? r * (j - 1) * (j - 2) * coeff[j - 3] : Complex{})) /
               (2. * j * i);
      };
      b[j] = advance(b, 1, a, c);
      db[j] = advance(db, 1, a, c) + advance(b, 0, da, dc);
      Real scale = 1 / std::pow(z, j);
      m += b[j] * scale;
      dm -= Real(j) * b[j] * scale;
      t += db[j] * scale;
      dt -= Real(j) * db[j] * scale;
    }
    Real df = (-da + dc / z) / z;
    return Outgoing{t, df * (1. + m - dm) + (f - i * z) * t - f * dt};
  };
  return {asymptotic(w, z, mu, nu), tangent(w, 0), tangent(0, w * w)};
}

struct Wave {
  Real tau, w;

  // x=log(r-1), A_h=tau/delta. Only w*dr_*/dx depends on log(delta).
  Inner inward(Real x, Inner a) const {
    Real v = std::exp(x), r = 1 + v;
    Real l = v / r, p = w * r * r / (v + tau), dp = p * v / (v + tau);
    auto h = a.tangent, y = a.y;
    Real b = p * h.b + dp * y.b;
    return {Rates{l, p}.apply(y, 1),
            {-2 * b, p * (h.a - h.c) + dp * (y.a - y.c) - 2 * l * h.b,
             2 * b - 4 * l * h.c}};
  }

  // x=log(r-1) also on the outside, to resolve the horizon.
  Outer outward(Real x, Outer a) const {
    Real v = std::exp(x), r = 1 + v, z = r * w;
    Real f = v * (v + tau) / (r * r), df = (-(2 - tau) + (1 - tau) / r) / r;
    auto y = a.y;
    Complex source = (1. + y.v + i * z * y.u) / (f * f);
    auto tangent = [&](Outgoing h, Real g) {
      return Outgoing{h.u + (-h.v - i * z * h.u) / f + g * source,
                      (z * z * h.u - i * z * h.v) / f + i * z * g * source};
    };
    Outer row{{y.u + (df - y.v - i * z * y.u) / f,
               (z * z * y.u - i * z * (y.v - df)) / f},
              tangent(a.mass, -1 / r), tangent(a.charge, 1 / (r * r))};
    return row * (v / r);
  }
};

// At the matching sphere, D=1/|W|^2. The imaginary part of phi* p is fixed
// by the flux. Differentiate the other three real entries and the outer row.
Real variation(Real r, Real z, Inner a, Outer b, Real dlog, Real dmu, Real dnu) {
  State y = a.y, dy = a.tangent * dlog;
  Complex F = 1. - i * z + b.y.v, m = 1. + b.y.u;
  Outgoing d = b.mass * dmu + b.charge * dnu;
  Complex fm = std::conj(F) * m;
  Complex dfm = std::conj(d.v) * m + std::conj(F) * d.u;
  Real Q = std::norm(F) * (1 - y.a) + z * z * std::norm(m) * (1 - y.c) +
           2 * z * (fm.real() * y.b + fm.imag() / (r * r));
  Real dQ = 2 * std::real(std::conj(F) * d.v) * (1 - y.a) - std::norm(F) * dy.a +
            z * z * (2 * std::real(std::conj(m) * d.u) * (1 - y.c) -
                     std::norm(m) * dy.c) +
            2 * z * (dfm.real() * y.b + fm.real() * dy.b + dfm.imag() / (r * r));
  return -dQ / (Q * Q);
}

struct Response {
  Real u, v; // slope derivatives per unit logarithmic-radius impulse
};

using Grid = std::map<Real, Response>;

// A unit fractional release means d(r^2 Q)=-(1-tau), hence a
// log-lapse jump by the following factor where the denominator is positive.
Real release_scale(Real tau, Real r) {
  Real q = 1 - tau;
  return q / (4 * r * r - 5 * (1 + q) * r + 6 * q);
}

Grid response(Real tau, int level, Grid grid) {
  const Real q = 1 - tau, maxstep = .0025 / level, zfar = 20 + 4 * level;
  std::vector<Inner> inner(grid.size());
  for (auto [k, weight] : quadrature(52 * level)) {
    Real w = tau * k / (4 * pi), scale = planck(k, weight) / tau;
    Wave wave{tau, w};
    auto increment = [&](Real x) {
      Real v = std::exp(x), rate = w * (1 + v) * (1 + v) / (v + tau);
      return maxstep / std::max(1., rate);
    };
    Inner a{};
    Real x = std::log(tau) - 35;
    size_t index = 0;
    for (auto &point : grid) {
      Real end = std::log(point.first - 1);
      while (x < end) {
        Real next = std::min(end, x + increment(x));
        a = step(a, x, next - x, [&](Real s, Inner b) { return wave.inward(s, b); });
        x = next;
      }
      inner[index++] = a;
    }
    Outer b = boundary(w, zfar, 2 - tau, q);
    x = std::log(zfar / w - 1);
    assert(zfar / w > grid.rbegin()->first);
    for (auto it = grid.rbegin(); it != grid.rend(); ++it) {
      Real r = it->first, end = std::log(r - 1);
      while (x > end) {
        Real next = std::max(end, x - increment(x));
        b = step(b, x, next - x, [&](Real t, Outer c) { return wave.outward(t, c); });
        x = next;
      }
      a = inner[--index];
      // Unit lapse (u) and transverse stress (v) impulses at this radius.
      Real dmu = -2 * (r - 1) * (1 - 2 * q / r);
      Real dnu = -(r - 1) * (4 * r - 1 - 5 * q);
      it->second.u += scale * variation(r, w * r, a, b, 1, dmu, dnu);
      it->second.v += scale * variation(r, w * r, a, b, 0, 2 * r, 2 * r * r);
    }
  }
  return grid;
}

// Push the smooth drop derivative to y=2x/(1-x^2). At zero release
// the variation of the layer width does not enter the drop derivative.
using Average = std::vector<std::pair<Real, Real>>;
Average smooth_weights(Real tau, Real radius, int level) {
  Average nodes;
  Real left = 0, total = 0;
  for (Real right : {1., 2., 4., 8., 16., 40.}) {
    for (auto [y, w] : quadrature(8 * level, left, right)) {
      Real x = y / (1 + std::sqrt(1 + y * y));
      Real weight = w / (2 + 2 * std::cosh(y));
      nodes.emplace_back(radius - tau * x, weight);
      nodes.emplace_back(radius + tau * x, weight);
      total += 2 * weight;
    }
    left = right;
  }
  assert(std::abs(total - 1) < 1e-10);
  return nodes;
}

Real smooth_value(const Grid &grid, const Average &nodes, Real tau) {
  Real value = 0;
  for (auto [r, w] : nodes)
    value += w * release_scale(tau, r) * grid.at(r).u;
  return value;
}

// Smooth lapse increase close to the horizon. Here r^2Q increases.
// H=r*f is integrated directly to preserve precision in f.
struct Horizon {
  Real H, B;
  Horizon operator+(const Horizon &b) const { return {H + b.H, B + b.B}; }
  Horizon operator*(Real h) const { return {H * h, B * h}; }
};

struct NearLayer {
  Real tau, delta, lapse, inner, outer, H, mu, nu;
  std::vector<Panel> panels;

  NearLayer(Real t, Real height, Real center, Real width, int level)
      : tau(t), delta(t * std::exp(height)), lapse(std::exp(-height)),
        inner((center - 1) - width), outer((center - 1) + width) {
    // inner and outer are distances from r=1.
    assert(inner > 0 && width > 0 && delta < 1 && height >= 0);
    Horizon a{inner * (inner + delta) / (1 + inner), 1 - delta};
    const int n = 160 * level;
    Real h = 2. / n;
    auto rates = [&](Real x, Horizon y, Rates *out) {
      Real r = center + width * x;
      Real chi = x < 0 ? 1 : 0, density = 0;
      if (std::abs(x) < 1) {
        Real e = std::exp(-std::abs(2 * x / (1 - x * x)));
        chi = (x > 0 ? e : 1) / (1 + e);
        density = e / ((1 + e) * (1 + e)) * 2 * (1 + x * x) /
                  std::pow(1 - x * x, 2);
      }
      assert(y.H > 0 && y.B >= 0 && y.B < r * r);
      Real dlog = height * density;
      if (out)
        *out = {width / r, width * r * std::exp(height * chi) / y.H};
      return Horizon{width * (1 - y.B / (r * r)) - 2 * y.H * dlog,
                     (r * r - 5 * r * y.H - y.B) * dlog};
    };
    for (int j = 0; j < n; ++j) {
      Real x = -1 + h * j;
      auto derivative = [&](Real v, Horizon y) { return rates(v, y, nullptr); };
      Panel p{h, {}, {}, {}};
      rates(x, a, &p.a);
      a = step(a, x, h / 2, derivative);
      rates(x + h / 2, a, &p.b);
      a = step(a, x + h / 2, h / 2, derivative);
      rates(x + h, a, &p.c);
      panels.push_back(p);
    }
    H = a.H;
    nu = a.B;
    mu = 1 + outer + nu / (1 + outer) - H;
  }

  // Propagate Z=phi_{r_*}/(w phi). The Wronskian fixes |phi|^2
  // as -1/(r^2 Im Z), so no horizon phase is required.
  Real transmission(Real k, Real maxstep, Real zfar) const {
    Real w = tau * k / (4 * pi);
    auto riccati = [&](Complex Z, Rates p) {
      return -w * p.optical * (1. + Z * Z) - 2 * p.log_radius * Z;
    };
    Complex Z = -i;
    Real x = std::log(delta) - 35;
    auto derivative = [&](Real t, Complex z) {
      Real v = std::exp(t), r = 1 + v;
      return riccati(z, {v / r, r * r / ((v + delta) * lapse)});
    };
    Real end = std::log(inner);
    while (x < end) {
      Real v = std::exp(x), rate = w * (1 + v) * (1 + v) / ((v + delta) * lapse);
      Real next = std::min(end, x + maxstep / std::max(1., rate));
      Z = step(Z, x, next - x, derivative);
      x = next;
    }
    for (const Panel &p : panels) {
      Real h = p.step;
      Complex a = riccati(Z, p.a), b = riccati(Z + h / 2 * a, p.b);
      Complex c = riccati(Z + h / 2 * b, p.b), d = riccati(Z + h * c, p.c);
      Z += h / 6 * (a + 2. * (b + c) + d);
    }
    // f via H(r)-H(outer) avoids a near cancellation at the joining sphere.
    auto metric = [&](Real v) {
      Real r = 1 + v;
      return (H + (v - outer) * (1 - nu / (r * (1 + outer)))) / r;
    };
    auto rhs = [&](Real t, Outgoing y) {
      Real v = std::exp(t), r = 1 + v, z = w * r;
      Real df = (-mu + nu / r) / r, f = metric(v);
      return Outgoing{y.u + (df - y.v - i * z * y.u) / f,
                      (z * z * y.u - i * z * (y.v - df)) / f} * (v / r);
    };
    x = std::log(zfar / w - 1);
    end = std::log(outer);
    Outgoing y = asymptotic(w, zfar, mu, nu);
    while (x > end) {
      Real v = std::exp(x), rate = w * v / metric(v);
      Real next = std::max(end, x - maxstep / std::max(1., rate));
      y = step(y, x, next - x, rhs);
      x = next;
    }
    Real r = 1 + outer, z = w * r;
    Complex row = 1. - i * z + y.v + z * (1. + y.u) * Z;
    assert(Z.imag() < 0);
    return -r * r * Z.imag() / std::norm(row);
  }

  Real power_slope(int level) const {
    Real value = 0;
    for (auto [k, weight] : quadrature(52 * level)) {
      Real D = transmission(k, .0025 / level, 20 + 4 * level);
      value += planck(k, weight) * (D - 1) / tau;
    }
    return value;
  }
};

// Output every value in units of s=(P0/(4 P_BB)-1)/tau. See transition.py.
void row(const char *kind, Real tau, Real r, Real amplitude, Real a, Real b) {
  assert(std::isfinite(a) && std::isfinite(b));
  std::printf("%s,%.10g,%.12g,%.6g,%.15g,%.4g\n", kind, tau, r, amplitude, b,
              std::abs(b - a));
}

void comparisons(Real tau, bool arc_only = false) {
  auto s = [tau](Model model, Real r, Real fraction, int level) {
    return slope(at_temperature(model, tau, level, r, fraction), tau, level);
  };
  Real a = s(Model::Charged, 5, 0, 1), b = s(Model::Charged, 5, 0, 2);
  row("rn", tau, 0, 0, a, b);
  row("arc", tau, 0, 1, s(Model::Optimal, 5, 1, 1) - a, s(Model::Optimal, 5, 1, 2) - b);
  if (arc_only)
    return;
  auto trial = [&](Real r, Real f) {
    row("trial", tau, r, f, s(Model::Smooth, r, f, 1) - a, s(Model::Smooth, r, f, 2) - b);
  };
  trial(6, 1);
  trial(6.4, .24);
  if (tau == .05675 || tau == .0568) {
    for (Real fraction : {0., .001, .002, .004})
      trial(6.4, fraction);
  }
  std::fflush(stdout);
}

// The common radial grid is passed to the coarse and fine calculations,
// with the quadrature points for the smooth response inserted separately.
void impulses(Real tau, bool near) {
  Grid radii;
  if (near) {
    for (int j = 0; j <= 80; ++j)
      radii[1 + std::pow(10., -6. + j / 20.)] = {};
    radii[1.00009142] = {};
  } else {
    for (int j = 80; j <= 200; ++j)
      radii[j / 20.] = {};
    for (int j = 6360; j <= 6420; ++j)
      radii[j / 1000.] = {};
  }
  Real center = near ? 1.0001 : 6.4, width = near ? .00005 : tau;
  auto compute = [&](int level) {
    auto nodes = smooth_weights(width, center, level);
    Grid start = radii;
    for (auto v : nodes)
      start[v.first] = {};
    auto g = response(tau, level, start);
    Real average = 0;
    if (near) {
      for (auto [r, w] : nodes)
        average += w * g.at(r).u;
    } else {
      average = smooth_value(g, nodes, tau);
    }
    return std::make_pair(std::move(g), average);
  };
  // The integrand at high temperatures needs more frequency nodes.
  auto a = compute(near ? 2 : 1), b = compute(near ? 3 : 2);
  for (auto &point : radii) {
    Real r = point.first;
    auto lo = a.first.at(r), hi = b.first.at(r);
    row("u", tau, r, 0, lo.u, hi.u);
    row("v", tau, r, 0, lo.v, hi.v);
    if (!near) {
      Real h = release_scale(tau, r);
      row("kernel", tau, r, 0, lo.u * h, hi.u * h);
    }
  }
  row(near ? "near-smooth" : "smooth", tau, center, 0, a.second, b.second);
  std::fflush(stdout);
}

} // namespace

int main() {
  std::puts("kind,tau,radius,fraction,value,refinement_delta");
  for (int j = 40; j <= 60; ++j)
    comparisons(j / 1000.);
  for (Real t : {.04909598, .04909599})
    comparisons(t, true);
  for (Real t : {.05675, .0568})
    comparisons(t);
  for (Real t : {.05, .056, .05675, .056788, .056789, .056790, .0568, .058, .06})
    impulses(t, false);
  for (Real t : {.7, .8, .9, .95})
    impulses(t, true);
  for (Real height : {0., .0025, .005, .01, .05, .1}) {
    auto value = [height](int level) {
      return NearLayer(.9, height, 1.0001, .00005, level).power_slope(level);
    };
    row("near", .9, 1.0001, height, value(2), value(3));
  }
}
