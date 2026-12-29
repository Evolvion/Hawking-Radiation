// Enclosure of the Planck integral from real Wronskian samples.
#pragma once
#include "nodes.hpp"

// The normalized thermal frequency k is sampled in [4c/5,6c/5].
// The matching radius r_b=32/w(c) is fixed on each such interval.
constexpr int degree = 2 * (samples - 1), order = 40;
using Column = std::array<B, samples>;
using Polynomial = std::array<B, degree + 1>;

struct Interpolator {
  Column nodes{};
  std::array<Column, samples> transform{}, chebyshev{};

  Interpolator() {
    for (int j = 0; j < samples; ++j) {
      B theta = B(2*j + 1) / (2*samples);
      nodes[j] = cospi(theta);
      for (int n = 0; n < samples; ++n)
        transform[n][j] = cospi(n * theta) * (n ? 2 : 1) / samples;
    }
    chebyshev[0][0] = 1;
    chebyshev[1][1] = 1;
    for (int n = 2; n < samples; ++n) {
      chebyshev[n][0] = -chebyshev[n-2][0];
      for (int j = 1; j <= n; ++j)
        chebyshev[n][j] = 2*chebyshev[n-1][j-1] - chebyshev[n-2][j];
    }
  }

  // Convert the approximate nodal centers to their interpolation polynomial.
  Column polynomial(const Column &values) const {
    Column p{};
    for (int n = 0; n < samples; ++n) {
      B a;
      for (int j = 0; j < samples; ++j)
        a.addmul(transform[n][j], values[j]);
      for (int j = n; j >= 0; j -= 2)
        p[j].addmul(a, chebyshev[n][j]);
    }
    return p;
  }

  Polynomial denominator(const Column &real, const Column &imag) const {
    auto x = polynomial(real), y = polynomial(imag);
    Polynomial q{};
    for (int j = 0; j < samples; ++j)
      for (int n = 0; n < samples; ++n) {
        q[j+n].addmul(x[j], x[n]);
        q[j+n].addmul(y[j], y[n]);
      }
    return q;
  }
};

// Shift and rescale Q(c+s*v) in powers of v.
Polynomial rescale(const Polynomial &Q, const B &c, const B &s) {
  Polynomial q{};
  q[0] = Q[degree];
  for (int n = degree - 1; n >= 0; --n) {
    for (int j = degree - n; j > 0; --j) {
      q[j] = q[j] * c;
      q[j].addmul(q[j-1], s);
    }
    q[0] = q[0]*c + Q[n];
  }
  return q;
}

struct Band {
  B mid, eps, prefactor = 15 / power(pi(), 4);
  Polynomial Q;
  int panels = 0;

  template <class Geometry>
  Band(const B &midpoint, const Geometry &g, const Interpolator &table) : mid(midpoint) {
    Column real{}, imag{};
    B err;
    for (int j = 0; j < samples; ++j) {
      Node p = node(g, mid, table.nodes[j]);
      real[j] = B(p.re);
      imag[j] = B(p.im);
      arb_max(err.x,err.x,p.error.x,precision);
    }
    // Interpolation at the Chebyshev roots has Lebesgue
    // constant <=sqrt(2*samples). The second term covers the analytic
    // interpolation and the end expansions, independent of the nodes.
    eps = 12 * err + 2 / power(B(10), 12);
    Q = table.denominator(real, imag);
  }

  B integrate(B c, B s, int depth = 0) {
    assert(depth < 20);
    auto q = rescale(Q, c, s);
    B tail;
    for (int j = degree; j > 0; --j)
      tail = 2 * (tail + abs(q[j]));
    B lower = q[0] - tail;
    if (!(lower > q[0] / 2 && lower > 0))
      return integrate(c-s/2, s/2, depth+1) + integrate(c+s/2, s/2, depth+1);
    ++panels;

    // Here k=z+a*v. Bound the Taylor tail on |v|<=2 and integrate
    // the polynomial on the real interval -1<=v<=1.
    B z = mid*(1 + c/5), a = mid*s/5;
    assert(z > 2*a);
    std::array<B, order + 1> ex{}, den{}, f{};
    ex[0] = expm1(z);
    ex[1] = (1 + ex[0]) * a;
    for (int j = 2; j <= order; ++j)
      ex[j] = ex[j-1]*a/j;
    for (int j = 0; j <= order; ++j)
      for (int i = 0; i <= j; ++i)
        den[j].addmul(ex[i], q[j-i]);
    f[0] = z*z*z;
    f[1] = 3*z*z*a;
    f[2] = 3*z*a*a;
    f[3] = a*a*a;
    B sum;
    for (int j = 0; j <= order; ++j) {
      for (int i = 1; i <= j; ++i)
        f[j].submul(den[i], f[j-i]);
      f[j] = f[j]/den[0];
      if (!(j % 2)) sum += f[j]/(j+1);
    }
    B result = 2*a*prefactor*sum;
    B envelope = power(z+2*a,3) / expm1(z-2*a);
    result.inflate(2*a*prefactor*envelope / (lower * power(B(2),order)));
    // Q=|P|^2 on the real interval. Replace its reciprocal by the
    // physical transmission via ||P|-|W||<=eps and the mean value bound.
    B m = sqrt(lower) - eps;
    assert(m > 0);
    B real_weight = power(z+a,3) / expm1(z-a);
    result.inflate(2*a*prefactor*real_weight * (2*eps) / power(m,3));
    return result;
  }
};

// The omitted parts are nonnegative and unitarity gives D <= 1/(4 t^2 k^2).
// Keep the compact-band integral separate until both tails are added.
struct Integral {
  B compact, tail;
  int bands, panels = 0;

  template <class Geometry>
  Integral(const Geometry &g, const Interpolator &table, int top, int count)
      : bands(count) {
    B high = top;
    for (int j=0; j<bands; ++j) {
      Band segment(high*5/6,g,table);
      compact += segment.integrate(0,1);
      panels += segment.panels;
      high = high*2/3;
    }
    tail = 60/(pi()*pi()*g.tau*g.tau)*(high + (top+1)/expm1(B(top)));
  }

  B with_tails(const char *label) const {
    B result = compact + tail/2;
    result.inflate(tail/2);
    std::printf("%s: %d bands, %d integration panels, ",label,bands,panels);
    result.print();
    std::puts("");
    return result;
  }
};
