// Static dipole on the limiting matter layer and direct finite-temperature
// wave checks on the two reference families. Floating-point diagnostics.
#include "scattering.hpp"

namespace {
struct Dipole {
  Complex phi, p; // p = r^2 g d phi/dr
  Dipole operator+(Dipole b) const { return {phi + b.phi, p + b.p}; }
  Dipole operator*(Real h) const { return {phi * h, p * h}; }

  Dipole derivative(Rates a, Real w) const {
    const Real r2 = a.radius * a.radius;
    return {(a.optical / r2) * p, (2 * a.lapse_dr - w * w * r2 * a.optical) * phi};
  }

  Dipole step(const Panel &panel, Real w) const {
    const Real h = panel.step;
    auto q1 = derivative(panel.a, w);
    auto q2 = (*this + q1 * (h / 2)).derivative(panel.b, w);
    auto q3 = (*this + q2 * (h / 2)).derivative(panel.b, w);
    auto q4 = (*this + q3 * h).derivative(panel.c, w);
    return *this + (q1 + (q2 + q3) * 2 + q4) * (h / 6);
  }
};

Real static_limit(int n) {
  Layer arc(Model::Optimal, 0, n, 5, 1);
  Real x = arc.inner - 1;
  Dipole y{x, arc.Ah * x * x}; // growing solution r-1 in the extremal core
  for (const auto &panel : arc.panels)
    y = y.step(panel, 0);
  // Project onto r-mu/2, eliminating the decaying Legendre solution Q_1.
  const Real r = arc.outer, mu = arc.mu, z = 2 * r / mu - 1;
  const Real q0 = std::atanh(1 / z), q1 = z * q0 - 1;
  const Real dq = (2 / mu) * (q0 - z / (z * z - 1));
  const Real du = y.p.real() / (r * (r - mu));
  const Real B = (y.phi.real() * dq - du * q1) / ((r - mu / 2) * dq - q1);
  const Real coefficient = (41. / 2016) / std::pow(arc.Ah * B, 2);
  std::printf("static panels %d  A0 %.13f  B1 %.13f  coefficient %.13f\n",
              n, arc.Ah, B, coefficient);
  return coefficient;
}

Real transmission(const Layer &layer, Real w, int level) {
  // Start with unit ingoing amplitude. The constant phase is immaterial.
  Dipole y{1, -i * w};
  auto advance = [&](Real x, Real end, auto rates) {
    while (x < end) {
      auto a = rates(x);
      Real h = std::min(end - x, (.006 / level) / std::max(1., w * a.optical));
      h = (x + h) - x;
      assert(h > 0);
      y = y.step({h, a, rates(x + h / 2), rates(x + h)}, w);
      x += h;
    }
  };
  advance(std::log(layer.delta) - 33 - 2 * level, std::log(layer.inner - 1),
          [&](Real x) {
            Real u = std::exp(x), r = 1 + u;
            return Rates{u / r, r * r / ((u + layer.delta) * layer.Ah), r, layer.Ah * u};
          });
  for (const auto &panel : layer.panels)
    y = y.step(panel, w);
  const Real z = 24 + 4 * level, q = layer.tail_charge;
  advance(std::log(layer.outer), std::log(z / w), [&](Real x) {
    Real r = std::exp(x), f = 1 - (layer.mu - q / r) / r;
    return Rates{1, r / f, r, r};
  });
  // The outgoing field, with its overall phase removed, is m/r.
  // Its negative radial momentum is F. The Wronskian is 2iw times
  // the incident amplitude, up to a unit complex phase.
  auto out = asymptotic(w, z, layer.mu, q, 1);
  const Complex m = 1. + out.u, F = 1. - i * z + out.v;
  const Complex W = F * y.phi + (w / z) * m * y.p;
  return 4 * w * w / std::norm(W);
}

Real scaled_power(Model model, Real tau, int level) {
  const Layer layer = at_temperature(model, tau, level);
  Real sum = 0;
  for (auto [k, weight] : quadrature(48 * level, 0, 48 + 4 * level)) {
    Real w = tau * k / (4 * pi);
    Real T = transmission(layer, w, level);
    assert(T > 0 && T <= 1);
    sum += planck(k, weight) * 3 * T / (4 * w * w);
  }
  return sum / std::pow(tau, 4);
}
} // namespace

int main() {
  Real lo = static_limit(128), hi = static_limit(256);
  assert(std::abs(lo - hi) < 1e-12 && std::abs(hi - .02112799) < 1e-9);
  for (auto model : {Model::Charged, Model::Optimal}) {
    Real limit = model == Model::Charged ? 41. / 2016 : hi;
    Real previous = 1;
    for (Real tau : {.01, .003, .001, .0001, .00001}) {
      Real a = scaled_power(model, tau, 1), b = scaled_power(model, tau, 2);
      std::printf("%-10s tau %.5g  dipole/tau^4 %.11f  refinement %.3g\n",
                  name(model), tau, b, std::abs(a - b));
      assert(std::abs(a - b) < 1e-9 && std::abs(b - limit) < previous);
      previous = std::abs(b - limit);
    }
    assert(previous < 1.2e-6);
  }
}
