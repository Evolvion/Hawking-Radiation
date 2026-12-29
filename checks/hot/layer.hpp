// Control, geometry and propagation through the near-horizon layer.
#pragma once
#include "dyadic.hpp"

constexpr int geometry_order = 80, wave_order = 32;
using Series = std::array<B, geometry_order + 1>;

Series operator+(Series p, const Series &q) {
  for (int j = 0; j <= geometry_order; ++j) p[j] += q[j];
  return p;
}
Series operator*(Series p, const B &c) {
  for (auto &v : p) v = v*c;
  return p;
}
Series operator*(const Series &p, const Series &q) {
  Series a{};
  for (int j = 0; j <= geometry_order; ++j)
    for (int k = 0; k <= j; ++k)
      a[j].addmul(p[k], q[j-k]);
  return a;
}
Series inverse(const Series &p) {
  Series a{};
  a[0] = 1/p[0];
  for (int j = 1; j <= geometry_order; ++j) {
    for (int k = 1; k <= j; ++k)
      a[j].submul(p[k], a[j-k]);
    a[j] = a[j]*a[0];
  }
  return a;
}
Series exponential(const Series &p) {
  Series a{};
  arb_exp(a[0].x, p[0].x, precision);
  for (int j = 1; j <= geometry_order; ++j) {
    for (int k = 1; k <= j; ++k)
      a[j].addmul(p[k]*k, a[j-k]);
    a[j] = a[j]/j;
  }
  return a;
}

// The smooth model prescribes log A = -L chi(x).
// Replace the endpoint strips by constant lapses.
// The proof bounds the perturbation due to this replacement separately.
Series lapse_series(const B &x, const B &h, const B &a, bool strip, const B &L) {
  assert(h > 0 && arb_le(h.x,(B(1)/32).x));
  const B edge = B(127)/128;
  if (strip) {
    assert(arb_le((x+h).x,(-edge).x) || arb_ge(x.x,edge.x));
    Series c{};
    c[0] = x < 0 ? a : B(1);
    return c;
  }
  assert(abs(x) + 4*h < 1);
  Series p{}, q{};
  p[0] = 1-x; p[1] = -h;
  q[0] = 1+x; q[1] = h;
  Series f = exponential(inverse(p) + inverse(q)*B(-1));
  f[0] += 1;
  return exponential(inverse(f)*(-L));
}

// X=A^2*r*f/d, Y=A*(r^2 Q-r^2-5r^2 f). The lapse derivative drops
// out of both equations. The independent panel variable runs from 0 to 1.
struct LayerBounds {
  B center, height;
  B xmin, xmax, ymax, bound;
};

struct LayerStep {
  std::array<I, wave_order> optical, damping;

  LayerStep(const B &x, const B &h, const B &d, const B &a,
            B &x0, B &y0, bool strip, const LayerBounds &box) {
    assert(x0 > box.xmin && x0 < box.xmax && abs(y0) < box.ymax);
    Series r{};
    r[0] = box.center + d*x;
    r[1] = d*h;
    Series A = lapse_series(x, h, a, strip, box.height);
    Series invr = inverse(r);
    Series diag = invr * (5*d*h);
    Series xy = A*invr*invr*(-h);
    Series yx = inverse(A)*(20*d*d*h);
    Series y0s = A*r*(-2*d*h);
    Series X{}, Y{};
    X[0] = x0; Y[0] = y0;
    for (int j = 0; j < geometry_order; ++j) {
      B u, v = y0s[j];
      for (int k = 0; k <= j; ++k) {
        u.submul(diag[k], X[j-k]);
        u.addmul(xy[k], Y[j-k]);
        v.addmul(diag[k], Y[j-k]);
        v.addmul(yx[k], X[j-k]);
      }
      X[j+1] = u/(j+1);
      Y[j+1] = v/(j+1);
      x0 += X[j+1];
      y0 += Y[j+1];
    }
    // The disk majorant applies to both geometry components.
    B tail = box.bound/(3*power(B(4),geometry_order));
    x0.inflate(tail);
    y0.inflate(tail);
    Series M = A*r*inverse(X)*h;
    for (int j = 0; j < wave_order; ++j) {
      optical[j] = I(M[j]);
      damping[j] = I(invr[j]*(2*d*h));
    }
  }

  State propagate(State v, I w) const {
    std::array<State, wave_order+1> u{};
    u[0] = v;
    for (int j = 0; j < wave_order; ++j) {
      I a, b, c;
      for (int k = 0; k <= j; ++k) {
        a = a + u[j-k].y * optical[k];
        b = b + u[j-k].x * optical[k];
        c = c + u[j-k].y * damping[k];
      }
      u[j+1] = {a*w/(j+1), -(b*w+c)/(j+1)};
      v.x = v.x + u[j+1].x;
      v.y = v.y + u[j+1].y;
    }
    return v;
  }
};

enum class Family { RN, Sharp, Smooth };

struct Exterior {
  B tau = B(9)/10, d = B(1)/20000;
  B inner, R, A, delta, q, H, nu, mu, p, b;
  std::vector<LayerStep> layer;

  void smooth(const B &H0, const LayerBounds &box) {
    B X = H0*A*A/d;
    B Y = A*(q - (1+inner)*(1+inner) - 5*(1+inner)*H0);
    auto add_panel = [&](const B &x, const B &h, bool strip = false) {
      layer.emplace_back(x,h,d,A,X,Y,strip,box);
    };
    add_panel(-B(1),B(1)/128,true);
    for (int j = 7; j >= 3; --j) {
      B h = B(1)/(8*(1 << j));
      for (int l = 8; l < 16; ++l) add_panel(l*h - 1,h);
    }
    for (int j = -24; j < 24; ++j) add_panel(B(j)/32,B(1)/32);
    for (int j = 3; j <= 7; ++j) {
      B h = B(1)/(8*(1 << j));
      for (int l = 16; l > 8; --l) add_panel(1 - l*h,h);
    }
    add_panel(B(127)/128,B(1)/128,true);
    assert(layer.size() == 130);
    // Restore the exact lapse on the two endpoint strips.
    X.inflate(1/power(B(10),48));
    Y.inflate(1/power(B(10),48));
    H = d*X;
    nu = R*R + 5*R*H + Y;
  }

  Exterior() = default;
  explicit Exterior(Family family) {
    A = 1;
    inner = 2*d;
    R = 1 + inner;
    if (family == Family::Sharp)
      A = B(10)/11;
    if (family == Family::Smooth) {
      A = 1 + expm1(-B(1)/10);
      inner = d;
      R = 1 + 3*d;
    }
    delta = tau/A;
    q = 1 - delta;
    B H0 = inner*(1 - q/(1+inner));
    if (family == Family::Smooth) {
      assert(q > B(5)/1000 && q < B(6)/1000);
      smooth(H0,{1+2*d,B(1)/10,B(65)/100,B(31)/10,B(101)/100,4});
    } else {
      H = H0*A*A;
      nu = R*R + (q-R*R)*A - 5*R*H0*A*(1-A);
    }
    mu = R + nu/R - H;
    p = H*R;
    b = 2*R - mu;
    assert(delta > B(89)/100 && delta < 1);
    assert(mu > 1 && mu < B(111)/100);
    assert(nu > 0 && nu < B(11)/100);
    assert(p > B(4)/100000 && b > B(89)/100);
  }

  void transfer(Vector &v, I w) const {
    for (const auto &step : layer) {
      assert(v.norm_bound() < 4*unit);
      v.real = step.propagate(v.real,w);
      v.imag = step.propagate(v.imag,w);
      // One grid unit covers the disk tail <= 2^-62.
      v.center(1);
    }
    if (!layer.empty()) v.center(1); // endpoint strips, below 10^-40
  }
};
