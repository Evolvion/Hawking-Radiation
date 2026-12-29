// Spherical response to one unit of integrated A' at tau=1 and R=10001/10000.
// See endpoint-certificate.md for the matching identity and all estimates.
#include "endpoint/integrate.hpp"

namespace endpoint {

constexpr int top = 42, bands = 200;

void check_endpoint_bounds() {
  static_assert(top == 42 && bands == 200 && bits == 54 && samples == 64 &&
                core_order == 8 && far_order == 32 && radial_order == 42 &&
                join_z == 38 && order == 44);
  const B d = offset();
  const B w0 = 5*B(top)/(24*pi()), w = 4*w0/3;
  const B zlo = 2*B(join_z)/3, zhi = 4*B(join_z)/3;
  const B zmin = 4*B(join_z)/5, zmax = 6*B(join_z)/5;
  assert(w0 < B(14)/5 && w < 4);
  assert(w+2*d*w < 4 && (3+4*d)*d*w*w < 1);

  // The combined core norm is bounded by sqrt(2)*sum (20*d)^j.
  assert(sqrt(B(2))/(1-20*d) < 2);
  assert((B(3)/2)*10/(1-B(1)/20) < 20);
  B core_error = 2*power(20*d, core_order+1);

  // A single majorant bounds each Laurent coefficient plus its tangent.
  std::array<B, far_order+4> b{};
  b[0] = 1;
  B m = 1, zm, residual;
  for (int j = 2; j <= far_order+3; ++j) {
    B rhs = (j*(j-1))*b[j-1]+(4*(j-1)*(j-1))*b[j-2];
    if (j >= 3) rhs += ((j-1)*(j-2))*b[j-3];
    if (j <= far_order) {
      b[j] = rhs/(2*j);
      B v = b[j]/power(zlo, j);
      m += v;
      zm += j*v;
    } else {
      residual += rhs/(j*power(zmin, j));
    }
  }
  B row = (2+2*zhi)*m+2*zm;
  const B row_limit = 220;
  assert(row < row_limit);
  // Bounds for |df|, z |d(1/f)|, z^3 |d(f_z/z)| on the real tail.
  B adot = 2*d*w, cdot = (3+4*d)*d*w*w;
  assert(adot/zlo+cdot/(zlo*zlo) < 1);
  assert((adot+cdot/zmin)/power(1-w/zmin, 2) < 1);
  assert(adot+2*cdot/zmin < 1);
  assert(expm1(w/(2*zmin*zmin)) < 1);
  assert(2*(1+B(6)/(far_order+1)+1/(zmin*zmin)) < 3);
  B row_error = 6*(1+3*zmax)*residual;

  // Finite-segment propagation and Chebyshev interpolation.
  const B center = B(14)/5;
  assert(1+expm1(B(12)) > join_z/(center*d));
  assert((join_z+12*center)/3 < 24);
  assert(4*center*(1+4*d+2*d*12)/3 < 4);
  B end_error = 5*(2*row_error+core_error*row_limit);
  assert(end_error < 1/power(B(10), 12));
  B M = 2*row_limit*5*(1+expm1(B(24))), rate = power(B(3), samples);
  assert(5*M/(rate-1/rate) < 1/power(B(10), 12));
  assert(sqrt(B(2*samples)) < 12);
  // Combined Taylor remainder for the row and its variation.
  assert(B(256)*66*(1+expm1(B(9)))/(3*power(B(4), radial_order)) < scaled(1));
}

// Separate absolute bounds before and after the retained frequency interval.
B omitted(const B &low) {
  const B factor = 15/power(pi(), 4), g = 4*pi(), cutoff = top;
  assert(low > 0 && low < g && cutoff > g);
  assert(1+expm1(B(80)) > g/low);
  // Integrate the absolute bounds derived in the final section of the notes.
  B left = factor*(50*g*g*low*(5+3*80)+15150*g*low*low);
  B right = factor*30300*g*(cutoff*cutoff+2*cutoff+2)/expm1(cutoff);
  assert(left < 1/power(B(10), 28));
  assert(right < 1/power(B(10), 10));
  std::puts("Low-frequency tail < 10^-28 in absolute value.");
  std::puts("High-frequency tail < 10^-10 in absolute value.");
  return left+right;
}

void replay() {
  check_endpoint_bounds();
  const Interpolator table;
  B high = top, sum;
  int panels = 0;
  for (int j = 0; j < bands; ++j) {
    EndpointBand band(high*5/6, table);
    sum += band.integrate(0, 1);
    panels += band.panels;
    high = high*2/3;
  }
  constexpr int scale = 1000000000;
  std::printf("%d bands, %d integration panels.\n", bands, panels);
  assert(sum*scale > -27624 && sum*scale < -27612);
  assert(sum*1000000 < -27);
  std::puts("-27624 < 10^9 K_middle < -27612");
  std::puts("K_middle < -27 / 1000000");
  sum.inflate(omitted(high));
  assert(sum*scale > -27626 && sum*scale < -27610);
  std::puts("-27626 < 10^9 K_c(1,10001/10000) < -27610");
}

} // namespace endpoint

int main() {
  endpoint::replay();
}
