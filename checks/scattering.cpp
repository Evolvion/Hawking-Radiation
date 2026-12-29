// Independent real-frequency experiment. No libraries beyond C++17.
// Integrates quadratic wave variables on the inside and the outgoing wave
// outside. No cold expansion or angular truncation estimate is used in
// computing the s-wave transmission. The output is a convergence check, not an
// interval certificate.
#include "scattering.hpp"

// Solve the cumulative-energy equation directly for the shift
// omega_u/(x_u T) = 1 + tau*r. Separate the Planck integral to
// avoid subtracting two nearly equal cumulative probabilities.
Real quantile(const Layer &layer, Real tau, Real total, Real x, Real u,
              Real step, Real z, int level) {
  Real left = 0;
  for (auto [k, weight] : quadrature(16 * level, 0, x))
    left += planck(k, weight) * deviation(layer, k, step, z) / tau;
  Real target = u * total - left;
  Real r = target / (x * planck(x));
  for (int j = 0; j < 5; ++j) {
    // Integrate over [x,x*(1+tau*r)] using the scaled variable in [0,1].
    Real area = 0;
    for (auto [v, weight] : quadrature(4 * level, 0, 1)) {
      Real k = x * (1 + tau * r * v);
      area += planck(k, weight) * (1 + deviation(layer, k, step, z));
    }
    Real error = x * r * area - target;
    if (std::abs(error) < 3e-15)
      return r;
    Real y = x * (1 + tau * r);
    r -= error / (x * planck(y) * (1 + deviation(layer, y, step, z)));
  }
  std::abort();
}

struct Result {
  Real slope, sample, width;
};
Result run(Model model, Real tau, int level) {
  Layer layer = at_temperature(model, tau, level);
  Real value = slope(layer, tau, level);
  Real step = .0025 / level, z = 20 + 4 * level;
  // The unperturbed Planck quartiles are bracketed by optimum.py.
  Real lo = quantile(layer, tau, value, 2.340185943684519, .25, step, z, level);
  Real hi = quantile(layer, tau, value, 4.965526146111529, .75, step, z, level);
  Real width = (hi - lo) / (1 + tau * lo);
  return {value, deviation(layer, 4, step, z) / tau, width};
}

int main() {
  std::puts("model,tau,s_wave_slope,refinement_delta,k4_slope,k4_refinement_"
            "delta,width_slope,width_refinement_delta");
  for (auto model : {Model::Charged, Model::Smooth, Model::Optimal}) {
    for (Real tau : {.1, .05, .045, .01, .003, .001, .0003, .0001, .00003,
                     .00001, 3e-6, 1e-6, 3e-7, 1e-7}) {
      Result a = run(model, tau, 1), b = run(model, tau, 2);
      std::printf("%s,%.8g,%.14f,%.3g,%.14f,%.3g,%.14f,%.3g\n", name(model),
                  tau, b.slope, std::abs(a.slope - b.slope), b.sample,
                  std::abs(a.sample - b.sample), b.width,
                  std::abs(a.width - b.width));
    }
  }
}
