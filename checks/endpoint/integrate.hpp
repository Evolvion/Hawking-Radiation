// Integrate the derivative on a single geometric frequency band.
#pragma once
#include "../hot/integrate.hpp"
#include "nodes.hpp"

namespace endpoint {

constexpr int order = 44;
static_assert(degree == 2*(samples-1) && order <= degree);

struct EndpointBand {
  B mid, eps, deps, prefactor = 15/power(pi(), 4);
  Polynomial Q{}, A{}, S{};
  int panels = 0;

  EndpointBand(const B &midpoint, const Interpolator &table) : mid(midpoint) {
    Column real{}, imag{}, dreal{}, dimag{};
    B err, derr;
    for (int j = 0; j < samples; ++j) {
      auto p = endpoint_node(mid, table.nodes[j]);
      real[j] = p.W.x; imag[j] = p.W.y;
      dreal[j] = p.tangent.x; dimag[j] = p.tangent.y;
      arb_max(err.x, err.x, p.error.x, precision);
      arb_max(derr.x, derr.x, p.derror.x, precision);
    }
    // Interpolation amplifies the maximum node error by less than 12.
    // Uniform end and analytic interpolation errors each cost 10^-12.
    eps = 12*err+2/power(B(10), 12);
    deps = 12*derr+2/power(B(10), 12);
    auto x = table.polynomial(real), y = table.polynomial(imag);
    auto u = table.polynomial(dreal), v = table.polynomial(dimag);
    // Q=|P|^2, A=-2 Re(conj(P) Pdot), S=|Pdot|^2 on the real axis.
    for (int i = 0; i < samples; ++i)
      for (int j = 0; j < samples; ++j) {
        Q[i+j].addmul(x[i], x[j]); Q[i+j].addmul(y[i], y[j]);
        A[i+j].addmul(x[i], u[j]); A[i+j].addmul(y[i], v[j]);
        S[i+j].addmul(u[i], u[j]); S[i+j].addmul(v[i], v[j]);
      }
    for (auto &t : A) t = -2*t;
  }

  B integrate(B c, B s, int depth = 0) {
    assert(depth < 20);
    auto q = rescale(Q, c, s);
    B tail;
    for (int j = degree; j > 0; --j)
      tail = 2*(tail+abs(q[j]));
    B lower = q[0]-tail;
    if (!(lower > q[0]/2 && lower > 0))
      return integrate(c-s/2, s/2, depth+1)+integrate(c+s/2, s/2, depth+1);
    ++panels;

    // Bound the numerator on |v|<=2 and the squared tangent on |v|<=1.
    auto t = rescale(A, c, s), norm = rescale(S, c, s);
    B numerator, deriv2;
    for (int j = degree; j >= 0; --j) {
      numerator = 2*numerator+abs(t[j]);
      deriv2 += abs(norm[j]);
    }
    B z = mid*(1+c/5), a = mid*s/5;
    assert(z > 2*a);
    std::array<B, order+1> ex{}, one{}, den{}, f{};
    ex[0] = expm1(z);
    ex[1] = (1+ex[0])*a;
    for (int j = 2; j <= order; ++j)
      ex[j] = ex[j-1]*a/j;
    // Divide k^3 A by (exp(k)-1) Q^2 in powers of v for k=z+av.
    const std::array<B, 4> k3 = {z*z*z, 3*z*z*a, 3*z*a*a, a*a*a};
    for (int j = 0; j <= order; ++j) {
      for (int i = 0; i <= j; ++i) {
        one[j].addmul(ex[i], q[j-i]);
        if (i < 4) f[j].addmul(k3[i], t[j-i]);
      }
      for (int i = 0; i <= j; ++i)
        den[j].addmul(one[i], q[j-i]);
    }
    B sum;
    for (int j = 0; j <= order; ++j) {
      for (int i = 1; i <= j; ++i)
        f[j].submul(den[i], f[j-i]);
      f[j] = f[j]/den[0];
      if (!(j%2)) sum += f[j]/(j+1);
    }
    B result = 2*a*prefactor*sum;
    B envelope = power(z+2*a, 3)/expm1(z-2*a);
    result.inflate(2*a*prefactor*envelope*numerator/(lower*lower*power(B(2), order)));
    // Replace both polynomials by the actual Wronskian and its tangent.
    B m = sqrt(lower)-eps;
    assert(m > 0 && deriv2 > 0);
    B real_weight = power(z+a, 3)/expm1(z-a);
    B error = 2*deps/power(m, 3)+6*eps*sqrt(deriv2)/power(m, 4);
    result.inflate(2*a*prefactor*real_weight*error);
    return result;
  }
};

} // namespace endpoint
