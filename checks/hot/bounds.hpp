// Common analytic error bounds in both spherical power certificates.
#pragma once
#include "integrate.hpp"

void check_common_bounds(const B &core_error) {
  static_assert(bits == 54 && samples == 64 && core_order == 6 && far_order == 28 &&
                join_z == 32 && radial_order == 36 && wave_order == 32 &&
                geometry_order == 80 && order == 40);
  // Majorants for the end expansion of m and z dm/dz.
  std::array<B, far_order+4> b{};
  b[0] = 1;
  B m = 1, derivative, residual;
  B z_disk = B(2)*join_z/3, z_real = B(4)*join_z/5;
  for (int j=2; j<=far_order+3; ++j) {
    B rhs = (j*(j-1))*b[j-1] + (3*(j-1)*(j-1))*b[j-2];
    if (j >= 3) rhs += ((j-1)*(j-2))*b[j-3];
    if (j <= far_order) {
      b[j] = rhs/(2*j);
      B v = b[j]/power(z_disk,j);
      m += v;
      derivative += j*v;
    } else {
      residual += rhs/(j*power(z_real,j));
    }
  }
  assert(m < 2 && derivative < 1);
  B row_bound = m*(1 + 8*B(join_z)/3) + derivative;
  assert(row_bound < 175);
  B potential = 3/(2*z_real*z_real) + 2/(3*power(z_real,3));
  assert(expm1(potential) < 1);
  B end_error = 2*(1 + 12*B(join_z)/5)*2*residual + core_error*row_bound;
  assert(end_error < 1/power(B(10),12));

  // Analytic Chebyshev interpolation error at optical exponent <=31.
  assert(expm1(B(31)) + 1 < 3*power(B(10),13));
  B growth = 2*175*(expm1(B(31))+1);
  B rate = power(B(3),samples);
  assert((5*growth)/(rate - 1/rate) < 1/power(B(10),12));
  assert(sqrt(B(2*samples)) < 12);

  // The radial Taylor estimates and endpoint replacements.
  assert(256*(expm1(B(9))+1)/(3*power(B(4),36)) < 1/power(B(2),52));
  assert(12*power(B(2),bits) < 3*power(B(4),32));
  assert(expm1(B(127)) > power(B(10),55));
  assert(1/power(B(10),40) < scaled(1));
}
