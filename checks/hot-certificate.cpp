// Outward-rounded certificate for the high-temperature comparison.
// See hot-certificate.md for the analytic estimates and build instructions.
#include "hot/bounds.hpp"

constexpr int bands = 66;

// Uniform analytic bounds for the complex Wronskian surrogate on each band.
void check_bounds() {
  static_assert(bands == 66);
  const B K = 32, w0 = (B(5)/6)*K*(B(9)/10)/(4*pi());
  const B w = w0*4/3;
  assert(w0 < 2 && w < B(23)/9 && w/(B(9)/10) < 3);
  assert(w*111/100 < 3 && w*w*11/100 < 1);

  // The core norm is <=sqrt(2) sum (10x)^j at x<=3/20000.
  const B z0 = B(3)/2000;
  assert(sqrt(B(2))/(1-z0) < 2);
  B core_error = 2*power(z0,core_order+1);
  assert(core_error < 1/power(B(10),18));

  assert(expm1(B(27)/2) > 640000);
  check_common_bounds(core_error);
}

int main() {
  check_bounds();
  const Interpolator table;
  Integral base(Exterior(Family::RN),table,32,bands);
  Integral jump(Exterior(Family::Sharp),table,32,bands);
  Integral layer(Exterior(Family::Smooth),table,32,bands);
  B limit = 1/power(B(10),9);
  assert(base.tail < limit && jump.tail < limit && layer.tail < limit);
  // Compact-band premise used in Lean, before adding either omitted tail.
  assert(base.compact-jump.compact > B(1)/1000000);
  // FiniteLayer.hot_comparison uses a 0.6-nanounit analytic tail bound.
  const B smooth_band = (layer.compact-base.compact)*1000000000;
  assert(10*smooth_band > -12614 && 10*smooth_band < -12586);
  std::puts("-12614 < 10^10 (smooth band - RN band) < -12586");
  B rn = base.with_tails("RN");
  B sharp = jump.with_tails("Sharp");
  B smooth = layer.with_tails("Smooth");
  const int scale = 1000000000;
  assert(rn*scale > 1792953093 && rn*scale < 1792953098);
  assert(sharp*scale > 1792951840 && sharp*scale < 1792951845);
  assert(smooth*scale > 1792951833 && smooth*scale < 1792951838);
  assert((sharp-rn)*scale > -1256 && (sharp-rn)*scale < -1250);
  assert((smooth-rn)*scale > -1262 && (smooth-rn)*scale < -1258);
  std::puts("-1256 < 10^9 (sharp - RN) < -1250");
  std::puts("-1262 < 10^9 (smooth - RN) < -1258");
  std::puts("Both spherical power decrements verified.");
}
