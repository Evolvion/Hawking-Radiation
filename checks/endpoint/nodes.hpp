// Validated real-frequency evaluation of the endpoint Wronskian and its tangent.
#pragma once
#include "../hot/dyadic.hpp"

namespace endpoint {

constexpr int core_order = 8, far_order = 32, radial_order = 42;
constexpr int join_z = 38;

B offset() { return B(1)/10000; }

struct Jet { Pair value, tangent; };

// At tau=1 the inverse-speed variation in the core is exactly 1.
// After removing (r-1)^(-iw), the triangular Taylor systems have
// the same indicial matrix nI-w(J+iI) at every order n>=1.
Jet endpoint_core(const B &w, const B &d) {
  Pair v{{1, 0}, {0, -1}}, dv{};
  Jet sum{v, dv};
  C j{}, dj{};
  B term = 1;
  for (int n = 1; n <= core_order; ++n) {
    // j and dj are the coefficients of V_2/(1+x) and its variation.
    j = v.b-j;
    dj = dv.b-dj;
    C k{B(n), -w}, det{B(n*n), (-2*n)*w};
    auto solve = [&](C a, C b) {
      return Pair{(k*a+b*w)/det, (k*b-a*w)/det};
    };
    dv = solve((dv.b+v.b)*w, (dv.a+v.a)*(-w)-dj*2);
    v = solve(v.b*w, v.a*(-w)-j*2);
    term = term*d;
    sum.value.a = sum.value.a + v.a*term;
    sum.value.b = sum.value.b + v.b*term;
    sum.tangent.a = sum.tangent.a + dv.a*term;
    sum.tangent.b = sum.tangent.b + dv.b*term;
  }
  return sum;
}

// Write f=1-a/z+c/z^2 with baseline a=w,c=0.
// The arrays contain the full terms b[j]/z^j, db[j]/z^j.
Jet endpoint_far(const B &w, const B &z, const B &d) {
  std::array<C, far_order+1> b{}, db{};
  b[0] = {1, 0};
  C m = b[0], zm{}, dm{}, dzm{};
  const B inv = 1/z, a = w*inv, da = -2*d*a, dc = -(3+4*d)*d*a*a;
  for (int j = 2; j <= far_order; ++j) {
    B n = j*(j-1), q = (j-1)*(j-1);
    C rhs = b[j-1]*n-b[j-2]*(q*a);
    C drhs = db[j-1]*n-(db[j-2]*a+b[j-2]*da)*q;
    if (j >= 3) drhs = drhs+b[j-3]*(dc*((j-1)*(j-2)));
    b[j] = rot(rhs)*(-inv/(2*j));
    db[j] = rot(drhs)*(-inv/(2*j));
    m = m+b[j];
    zm = zm-b[j]*j;
    dm = dm+db[j];
    dzm = dzm-db[j]*j;
  }
  Pair row{(m-zm)*(1-a)-rot(m)*z, m*z};
  Pair tangent{(dm-dzm)*(1-a)+(m-zm)*(dc-da)-rot(dm)*z, dm*z};
  return {row, tangent};
}

// Inward step in r=r0-h*s. p=r^2 f has variation d(2r-3-4d).
// In the differentiated recurrence the additional right-hand side is
// -(dp(r0-h*s)/p(r0))*(K,L)=(tilt+s*slope)*(K,L).
struct EndpointStep {
  I A, B2, omega, e, ee, e2, tilt, slope;

  EndpointStep(const B &r, const B &h, const B &w, const B &d) {
    B p = r*(r-1), ratio = h/p;
    B a = ratio*(2*r-1), b = h*ratio, c = h/r, z = ratio*w*r*r;
    B u = d*(3+4*d-2*r)/p, v = 2*d*ratio;
    assert(h > 0 && 4*c < 1 && a > 0 && b > 0 && v > 0);
    B denom = 1-4*a-16*b;
    assert(denom > 0);
    B rotation = z*(1+4*c)*(1+4*c)/denom;
    assert(4*(rotation+2*c/(1-4*c)) < 9);
    assert(rotation*(abs(u)+4*v)/denom < 16);
    A = I(a); B2 = I(b); omega = I(z);
    e = I(c); ee = I(c*c); e2 = I(2*c);
    tilt = I(u); slope = I(v);
  }

  void propagate(State &row, State &direction) const {
    I X = row.x, Y = row.y, U = direction.x, V = direction.y;
    I X1, X2, Y1, Y2, K1, K2, L1, L2, J;
    I U1, U2, V1, V2, P1, P2, Q1, Q2, H;
    // K,L are the two coefficients of L(C), P,Q those of L(T).
    for (int j = 0; j < radial_order; ++j) {
      I K = A*K1-B2*K2-omega*(Y-e2*Y1+ee*Y2);
      I L = A*L1-B2*L2+omega*(X-e2*X1+ee*X2);
      I P = A*P1-B2*P2-omega*(V-e2*V1+ee*V2)+tilt*K+slope*K1;
      I Q = A*Q1-B2*Q2+omega*(U-e2*U1+ee*U2)+tilt*L+slope*L1;
      J = Y+e*J;
      H = V+e*H;
      K2 = K1; K1 = K; L2 = L1; L1 = L;
      X2 = X1; X1 = X; Y2 = Y1; Y1 = Y;
      P2 = P1; P1 = P; Q2 = Q1; Q1 = Q;
      U2 = U1; U1 = U; V2 = V1; V1 = V;
      X = K/(j+1);
      Y = (L-e2*J)/(j+1);
      U = P/(j+1);
      V = (Q-e2*H)/(j+1);
      row.x = row.x+X; row.y = row.y+Y;
      direction.x = direction.x+U; direction.y = direction.y+V;
    }
  }
};

struct EndpointNode { C W, tangent; B error, derror; };

EndpointNode endpoint_node(const B &mid, const B &cosine) {
  const B d = offset(), R = 1+d;
  B w0 = mid/(4*pi()), w = w0*(1+cosine/5);
  B z = join_z*(1+cosine/5);
  Jet incoming = endpoint_core(w, d), outgoing = endpoint_far(w, z, d);
  Vector row(outgoing.value), direction(outgoing.tangent);
  B x = join_z/w0-R;
  int panels = 0;
  while (!arb_is_zero(x.x)) {
    assert(x > 0 && ++panels < 5000);
    B r = R+x, p = r*(r-1);
    // The disk checks validate the proposed step independently of this heuristic.
    B h1 = 3*p/(20*(2*r-1)), h2 = 6*p/(25*w*r*r);
    B h = h1 < h2 ? h1 : h2;
    B next = x > h ? (x-h).midpoint() : B(0);
    EndpointStep step(r, x-next, w, d);
    assert(row.norm_bound() < 256*unit && direction.norm_bound() < 256*unit);
    step.propagate(row.real, direction.real);
    step.propagate(row.imag, direction.imag);
    // A single grid unit bounds the local Taylor tail for each vector.
    row.center(1);
    direction.center(1);
    x = next;
  }
  auto dot = [](const Pair &x, const Pair &y) { return x.a*y.a+x.b*y.b; };
  C W = dot(row.mid(), incoming.value);
  C T = dot(direction.mid(), incoming.value)+dot(row.mid(), incoming.tangent);
  B error = 2*scaled(row.error)+W.x.radius()+W.y.radius();
  // Between any two steps the off-diagonal transfer norm is <4.
  B derror = 2*(scaled(direction.error)+5*scaled(row.error))+T.x.radius()+T.y.radius();
  return {{W.x.midpoint(), W.y.midpoint()}, {T.x.midpoint(), T.y.midpoint()}, error, derror};
}

} // namespace endpoint
