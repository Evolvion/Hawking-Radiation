// End expansions and contractive radial transfer at each Chebyshev node.
#pragma once
#include "layer.hpp"
constexpr int core_order = 6, far_order = 28;
constexpr int radial_order = 36;
constexpr int samples = 64;
constexpr int join_z = 32;

// The input core pair is (phi,p=phi_*/w) after removing the incoming
// phase (r-1)^(-i theta). Its finite Taylor recurrence at the horizon
// solves (n I-theta*(J+iI)) V_n = sum_{j<n} B_j V_{n-1-j}.
Pair core(B delta, B theta, B distance) {
  std::array<Pair, core_order + 1> v{};
  v[0] = {{1, 0}, {0, -1}};
  Pair value = v[0];
  B power_x = 1;
  for (int n = 1; n <= core_order; ++n) {
    Pair rhs{};
    B h = (2 * delta - 1) / delta;
    for (int j = 0; j < n; ++j) {
      auto coef = v[n - 1 - j];
      rhs.a = rhs.a + coef.b * (theta * h);
      rhs.b = rhs.b - coef.a * (theta * h) - coef.b * B(j % 2 ? -2 : 2);
      h = (B(j == 0 ? 1 : 0) - h / delta);
    }
    C d{B(n), -theta}, det{B(n * n), (-2 * n) * theta};
    v[n].a = (d * rhs.a + rhs.b * theta) / det;
    v[n].b = (d * rhs.b - rhs.a * theta) / det;
    power_x = power_x * distance;
    value.a = value.a + v[n].a * power_x;
    value.b = value.b + v[n].b * power_x;
  }
  return value;
}

// Truncated outgoing solution m=r*psi*exp(-i*w*r_*).
// b_j contains the full term, including z^(-j).
Pair far(B mu, B nu, B w, B z) {
  std::array<C, far_order + 1> b{};
  b[0] = {1, 0};
  C m = b[0], deriv{};
  B inv = B(1) / z, a = mu * w * inv, c = nu * w * w * inv * inv;
  for (int j = 2; j <= far_order; ++j) {
    C rhs = b[j - 1] * B(j * (j - 1)) - b[j - 2] * (a * ((j - 1) * (j - 1)));
    if (j >= 3)
      rhs = rhs + b[j - 3] * (c * ((j - 1) * (j - 2)));
    b[j] = rot(rhs) * (-inv / (2 * j));
    m = m + b[j];
    deriv = deriv - b[j] * B(j);
  }
  return {(m - deriv) * (1 - a + c) - rot(m) * z, m * z};
}

// With r=r0-h*s, write e=h/r0, p=r^2 f=p0(1-A*s+B*s^2) and
// omega=h*w/f0. K=X', L=Y'+2eY/(1-e*s) for the radial row (X,Y).
// The equations are (1-A*s+B*s^2)(K,L)=omega*(1-e*s)^2*(-Y,X).
struct Step {
  I A, B2, omega, e, ee, e2, loss;

  Step(const B &x, const B &h, const B &w, const Exterior &g, bool outward = false) {
    B r = g.R+x, p = g.p+x*(g.b+x), ratio = h/p;
    B a = ratio*(2*x+g.b), b = h*ratio, c = h/r, z = ratio*w*r*r;
    // On |s|<=4 the row matrix has operator norm <9/4.
    assert(h > 0 && c*4 < 1 && a > 0 && b > 0);
    B denom = 1 - 4*a - 16*b;
    assert(denom > 0);
    B growth = z*(1+4*c)*(1+4*c)/denom + 2*c/(1-4*c);
    assert(4*growth < 9);
    A = I(a); B2 = I(b); omega = I(z);
    e = I(c); ee = I(c*c); e2 = loss = I(2*c);
    // On a core step r=r0+h*s, U has the opposite damping sign in dr.
    // The loss coefficient in the s equation therefore stays positive.
    if (outward) {
      A = -A;
      omega = -omega;
      e = -e;
      e2 = -e2;
    }
  }

  State propagate(State v) const {
    I X = v.x, Y = v.y;
    I X1, X2, Y1, Y2, K1, K2, L1, L2, J;
    for (int j = 0; j < radial_order; ++j) {
      I K = A*K1 - B2*K2 - omega*(Y-e2*Y1+ee*Y2);
      I L = A*L1 - B2*L2 + omega*(X-e2*X1+ee*X2);
      J = Y + e*J;
      K2 = K1; K1 = K;
      L2 = L1; L1 = L;
      X2 = X1; X1 = X;
      Y2 = Y1; Y1 = Y;
      X = K/(j+1);
      Y = (L-loss*J)/(j+1);
      v.x = v.x+X;
      v.y = v.y+Y;
    }
    return v;
  }
};

struct Node {
  B re, im, error;
};

// Recenter every radial step. Real inward propagation is contractive
// in the Euclidean row norm. Add endpoint widths and truncation errors
// to one scalar uncertainty budget.
Node match(const Exterior &g, const B &w0, const B &w, const B &z, Vector incoming) {
  g.transfer(incoming,I(w));
  Vector row(far(g.mu,g.nu,w,z));
  B x = join_z/w0 - g.R;
  int panels = 0;
  while (!arb_is_zero(x.x)) {
    assert(x > 0 && ++panels < 5000);
    B r = g.R+x, p = g.p+x*(g.b+x);
    // Heuristic proposal. The disk test in Step certifies the step.
    B h1 = 3*p/(20*(2*x+g.b)), h2 = 6*p/(25*w*r*r);
    B h = h1 < h2 ? h1 : h2;
    B next = x > h ? (x-h).midpoint() : B(0);
    Step s(x,x-next,w,g);
    assert(row.norm_bound() < 256*unit);
    row.real = s.propagate(row.real);
    row.imag = s.propagate(row.imag);
    // Local Cauchy tail <=256*exp(9)/(3*4^36)<2^-52.
    row.center(4);
    x = next;
  }
  Pair c = row.mid(), v = incoming.mid();
  C W = c.a*v.a + c.b*v.b;
  B error = 2*scaled(row.error) + scaled(incoming.error)*scaled(row.norm_bound());
  error += W.x.radius()+W.y.radius();
  return {W.x.midpoint(),W.y.midpoint(),error};
}

Node node(const Exterior &g, const B &mid, const B &cosine) {
  B w0 = mid*g.tau/(4*pi()), w = w0*(1+cosine/5);
  B z = join_z*(1+cosine/5);
  Vector incoming(core(g.delta,w/g.tau,g.inner));
  return match(g,w0,w,z,incoming);
}
