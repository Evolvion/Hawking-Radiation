// Shared radial integration for scattering.cpp, transition.cpp and dipole.cpp.
// Single-translation-unit executables. The optional center and release
// parameters are used only for the smooth-layer model.
#pragma once
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <complex>
#include <cstdio>
#include <cstdlib>
#include <vector>

using Real = double;
using Complex = std::complex<Real>;
const Real pi = std::acos(-1.0);
const Complex i{0, 1};
enum class Model { Charged, Smooth, Optimal };
const char *name(Model m) {
  switch (m) {
  case Model::Charged:
    return "RN";
  case Model::Smooth:
    return "smooth-r5";
  case Model::Optimal:
    return "limit-arc";
  }
  return "";
}

// Write p=phi_{r_*}/w. To resolve a very small change in transmission,
// integrate a=1-|phi|^2, b=Re(conj(phi)*p), c=1-|p|^2. The remaining
// imaginary part is exactly -1/r^2 by flux conservation. The rates for
// an arbitrary independent variable x are d log r/dx and dr_*/dx.
struct State {
  Real a, b, c;
  State operator+(const State &z) const { return {a + z.a, b + z.b, c + z.c}; }
  State operator*(Real h) const { return {a * h, b * h, c * h}; }
};
struct Rates {
  Real log_radius, optical;
  // The dipole equation also uses r and A dr/dx at each wave node.
  Real radius = 0, lapse_dr = 0;
  State apply(State y, Real w) const {
    Real v = w * optical;
    return {-2 * v * y.b, v * (y.a - y.c) - 2 * log_radius * y.b,
            2 * v * y.b + 4 * log_radius * (1 - y.c)};
  }
};
struct Panel {
  Real step;
  Rates a, b, c;
  State evolve(State y, Real w) const {
    const auto k1 = a.apply(y, w);
    const auto k2 = b.apply(y + k1 * (step / 2), w);
    const auto k3 = b.apply(y + k2 * (step / 2), w);
    const auto k4 = c.apply(y + k3 * step, w);
    return y + (k1 + (k2 + k3) * 2 + k4) * (step / 6);
  }
};
struct Geometry {
  Real mass, logA; // 2m (or L for the optimal arc), log of A/A_h
  Geometry operator+(Geometry x) const {
    return {mass + x.mass, logA + x.logA};
  }
  Geometry operator*(Real h) const { return {mass * h, logA * h}; }
};
struct Layer {
  Model model;
  Real delta, inner, outer, mu, Ah, center, fraction, tail_charge;
  std::vector<Panel> panels;

  // Drop a fraction of r^2 Q = 1-delta across a smooth layer of
  // half-width delta. The remaining fraction sets the charged tail.
  // The extension by constants at the ends is smooth.
  Geometry smooth(Real x, Geometry z, Rates &rates) const {
    Real r = center + delta * x;
    Real q = x < 0 ? 1 : 0, dq = 0;
    if (std::abs(x) < 1) {
      Real u = 2 * x / (1 - x * x);
      Real e = std::exp(-std::abs(u));
      q = (x > 0 ? e : 1) / (1 + e);
      dq = -e / ((1 + e) * (1 + e)) * 2 * (1 + x * x) / std::pow(1 - x * x, 2);
    }
    q = (1 - fraction) + fraction * q;
    dq *= fraction;
    Real Q = (1 - delta) * q / (r * r), f = 1 - z.mass / r;
    assert(f > .5 && f < 1);
    Real dlogA = -(1 - delta) * dq / (r * r * (5 * f + Q - 1));
    rates = {delta / r, delta / (std::exp(z.logA) * f), r, delta * std::exp(z.logA)};
    return {Q * delta + 2 * r * f * dlogA, dlogA};
  }
  // Unsmooth finite-width supporting arc, used only as a check of
  // the limiting profile. x here is the decreasing parameter c.
  static Real arc_x(Real c) {
    const Real l = .6010968657618356;
    Real lo = 2.3, hi = 2.9;
    for (int j = 0; j < 51; ++j) {
      Real x = (lo + hi) / 2;
      Real R = -8 * x * x + (3 + l) * (8 * x - 5) + c * (-36 - 4 * l + 40 / x) +
               8 * (l - 3) * c * c / (x * x);
      if (R > 0)
        lo = x;
      else
        hi = x;
    }
    return (lo + hi) / 2;
  }
  Geometry arc(Real c, Geometry z, Rates &rates) const {
    const Real l = .6010968657618356;
    Real x = arc_x(c), r = x * z.mass, f = 1 - 1 / x + c / (x * x);
    Real Rx = -16 * x + 8 * (3 + l) - 40 * c / (x * x) -
              16 * (l - 3) * c * c / (x * x * x);
    Real Rc = -36 - 4 * l + 40 / x + 16 * (l - 3) * c / (x * x);
    Real N = 2 * x - 3 + 4 * c / x,
         D = 4 * x * x - (5 + 4 * c) * x + 12 * c - 8 * c * c / x;
    Real rate = N / D - Rc / (x * Rx);
    assert(rate < 0 && f > .5);
    rates = {rate, r * rate / (std::exp(z.logA) * f), r, r * rate * std::exp(z.logA)};
    return {z.mass * N / D, -1 / D};
  }
  Geometry at(Real x, Geometry z, Rates &rates) const {
    return model == Model::Smooth ? smooth(x, z, rates) : arc(x, z, rates);
  }
  Layer(Model m, Real d, int n, Real R, Real release)
      : model(m), delta(d), center(R), fraction(release) {
    // The static dipole uses the limiting optimal arc at d = 0.
    assert((d > 0 || (d == 0 && m == Model::Optimal)) && d < 1);
    assert(fraction >= 0 && fraction <= 1);
    tail_charge = (m == Model::Charged ? 1 - d :
                   m == Model::Smooth ? (1 - d) * (1 - fraction) : 0);
    Ah = 1;
    inner = outer = 5;
    mu = 2 - d;
    if (m == Model::Charged)
      return;
    bool thin = m == Model::Smooth;
    Real start = thin ? -1 : (1 - d) / std::pow(2 - d, 2);
    Real end = thin ? 1 : 0;
    if (thin) {
      inner = center - d;
      outer = center + d;
    }
    Real h = (end - start) / n;
    Geometry y{thin ? 2 - d - (1 - d) / inner : 2 - d, 0};
    for (int j = 0; j < n; ++j) {
      Rates a, b, c;
      Real x = start + j * h;
      // Each wave midpoint gets a freshly integrated half step.
      auto advance = [&](Real t, Geometry z, Real dt, Rates &initial) {
        Rates mid;
        auto k1 = at(t, z, initial);
        auto k2 = at(t + dt / 2, z + k1 * (dt / 2), mid);
        auto k3 = at(t + dt / 2, z + k2 * (dt / 2), mid);
        auto k4 = at(t + dt, z + k3 * dt, mid);
        return z + (k1 + (k2 + k3) * 2 + k4) * (dt / 6);
      };
      y = advance(x, y, h / 2, a);
      y = advance(x + h / 2, y, h / 2, b);
      at(x + h, y, c);
      panels.push_back({h, a, b, c});
    }
    // M = mu - tail_charge/r for the exterior. The arc already uses mu.
    mu = y.mass + tail_charge / outer;
    Ah = std::exp(-y.logA);
    if (!thin) {
      inner = arc_x(start) * (2 - d);
      outer = arc_x(0) * mu;
    }
    for (auto &p : panels) {
      for (Rates *node : {&p.a, &p.b, &p.c}) {
        node->optical /= Ah;
        node->lapse_dr *= Ah;
      }
    }
  }
};

// In the exact exterior factor out e^{i w r_*}. Write u=m-1 where
// m=r psi e^{-i w r_*}, and v=F-(1-iz) with F=-r^2 psi_{r_*}e^{-i w r_*}.
// Propagate only the differences from the free outgoing wave.
struct Outgoing {
  Complex u, v;
  Outgoing operator+(const Outgoing &y) const { return {u + y.u, v + y.v}; }
  Outgoing operator*(Real h) const { return {u * h, v * h}; }
};

Outgoing asymptotic(Real w, Real z, Real mu, Real charge2, int ell = 0) {
  std::array<Complex, 25> b{};
  b[0] = 1;
  Real a = mu * w, c = charge2 * w * w, f = 1 - a / z + c / (z * z);
  const int barrier = ell * (ell + 1);
  b[1] = (barrier / 2.) * i;
  Complex m = b[1] / z, dm = -m / z;
  for (int j = 2; j < int(b.size()); ++j) {
    b[j] = (Real(j * (j - 1) - barrier) * b[j - 1] - a * (j - 1) * (j - 1) * b[j - 2] +
            (j >= 3 ? c * (j - 1) * (j - 2) * b[j - 3] : Complex{})) /
           (2. * j * i);
    auto term = b[j] / std::pow(z, j);
    m += term;
    dm -= Real(j) * term / z;
  }
  return {m, (-a / z + c / (z * z)) + (f - i * z) * m - f * z * dm};
}

Real deviation(const Layer &layer, Real k, Real max_step, Real far_z) {
  Real d = layer.delta, w = layer.Ah * d * k / (4 * pi);
  State y{0, 0, 0};
  // Start near the horizon with an arbitrary overall phase.
  Real a = std::log(d) - 35, b = std::log(layer.inner - 1);
  auto core = [&](Real x) {
    Real v = std::exp(x), r = 1 + v;
    return Rates{v / r, r * r / ((v + d) * layer.Ah)};
  };
  auto integrate = [&](Real start, Real end, auto rates) {
    for (Real s = start; s < end;) {
      Rates r = rates(s);
      Real h =
          std::min(end - s, max_step / std::max(1., std::abs(w * r.optical)));
      // Use the step representable on this log-radius grid.
      h = (s + h) - s;
      Panel panel{h, r, rates(s + h / 2), rates(s + h)};
      y = panel.evolve(y, w);
      s += h;
    }
  };
  integrate(a, b, core);
  for (auto &p : layer.panels)
    y = p.evolve(y, w);
  Real q = layer.tail_charge;
  auto derivative = [&](Real x, Outgoing h) {
    Real r = std::exp(x), z = r * w, df = (-layer.mu + q / r) / r, f = 1 + df;
    return Outgoing{h.u + (df - h.v - i * z * h.u) / f,
                    (z * z * h.u - i * z * (h.v - df)) / f};
  };
  Outgoing out = asymptotic(w, far_z, layer.mu, q);
  Real limit = std::log(layer.outer);
  for (Real s = std::log(far_z / w); s > limit;) {
    Real r = std::exp(s), f = 1 - layer.mu / r + q / (r * r);
    Real h = -std::min(s - limit, max_step / std::max(1., w * r / f));
    h = (s + h) - s;
    auto k1 = derivative(s, out);
    auto k2 = derivative(s + h / 2, out + k1 * (h / 2));
    auto k3 = derivative(s + h / 2, out + k2 * (h / 2));
    auto k4 = derivative(s + h, out + k3 * h);
    out = out + (k1 + (k2 + k3) * 2 + k4) * (h / 6);
    s += h;
  }
  Real r = layer.outer, z = w * r;
  Complex dF = out.v - i * z, m = 1. + out.u, fm = std::conj(1. + dF) * m;
  // W=F*phi+z*m*p. Form |W|^2-1 before division to avoid cancellation.
  Real diff = (2 * std::real(dF) + std::norm(dF)) * (1 - y.a) - y.a +
              z * z * std::norm(m) * (1 - y.c) +
              2 * z * (std::real(fm) * y.b + std::imag(fm) / (r * r));
  return -diff / (1 + diff);
}

// Integrate a Planck-weighted function against ordinary Gaussian weights.
Real planck(Real k, Real weight = 1) {
  return weight * 15 * std::pow(k, 3) / (std::pow(pi, 4) * std::expm1(k));
}

// n-point Gauss-Legendre on [left,right].
std::vector<std::pair<Real, Real>> quadrature(int n, Real left = 0,
                                              Real right = 56) {
  std::vector<std::pair<Real, Real>> nodes;
  for (int j = 0; j < n; ++j) {
    Real x = std::cos(pi * (j + .75) / (n + .5)), dp = 0;
    for (int it = 0; it < 10; ++it) {
      Real p0 = 1, p1 = x;
      for (int k = 2; k <= n; ++k) {
        Real p = ((2 * k - 1) * x * p1 - (k - 1) * p0) / k;
        p0 = p1;
        p1 = p;
      }
      dp = n * (p0 - x * p1) / (1 - x * x);
      x -= p1 / dp;
    }
    Real k = left + .5 * (right - left) * (1 + x);
    Real weight = (right - left) / ((1 - x * x) * dp * dp);
    nodes.emplace_back(k, weight);
  }
  return nodes;
}

// Meet the prescribed dimensionless temperature, including redshift.
Layer at_temperature(Model model, Real tau, int level, Real center = 5,
                     Real fraction = 1) {
  int panels = 160 * level;
  Real delta = tau;
  for (int it = 0; it < 9; ++it) {
    Real trial = tau / Layer(model, delta, panels, center, fraction).Ah;
    if (std::abs(trial - delta) < 1e-14 * tau)
      break;
    delta = trial;
  }
  Layer layer(model, delta, panels, center, fraction);
  assert(std::abs(layer.Ah * delta / tau - 1) < 2e-13);
  return layer;
}

Real slope(const Layer &layer, Real tau, int level) {
  Real slope = 0, step = .0025 / level, z = 20 + 4 * level;
  for (auto [k, weight] : quadrature(52 * level)) {
    slope += planck(k, weight) * deviation(layer, k, step, z) / tau;
  }
  return slope;
}
