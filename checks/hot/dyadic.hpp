// Outward-rounded integer intervals in units of 2^-54.
#pragma once
#include "ball.hpp"
#include <limits>

using Z = std::int64_t;
using Wide = __int128;
static_assert(sizeof(slong) == sizeof(Z));
constexpr int bits = 54;
constexpr Z unit = Z(1) << bits;

Z narrow(Wide x) {
  assert(x >= std::numeric_limits<Z>::min() && x <= std::numeric_limits<Z>::max());
  return static_cast<Z>(x);
}
B scaled(Z x) {
  B b;
  arb_set_si(b.x, x);
  arb_mul_2exp_si(b.x,b.x,-bits);
  return b;
}

struct I {
  Z l = 0, h = 0;
  I() = default;
  I(Z x, Z y) : l(x), h(y) {}
  explicit I(const B &a) {
    assert(arb_is_finite(a.x));
    arf_t left, right;
    arf_init(left);
    arf_init(right);
    arb_get_interval_arf(left,right,a.x,precision);
    arf_mul_2exp_si(left,left,bits);
    arf_mul_2exp_si(right,right,bits);
    assert(arf_cmpabs_2exp_si(left,62) < 0 && arf_cmpabs_2exp_si(right,62) < 0);
    l = arf_get_si(left, ARF_RND_FLOOR);
    h = arf_get_si(right, ARF_RND_CEIL);
    arf_clear(left);
    arf_clear(right);
    assert(l <= h);
  }
  void center(Z &error) {
    Z m = narrow((Wide(l)+h)/2);
    error = narrow(Wide(error)+std::max(Wide(m)-l, Wide(h)-m));
    l = h = m;
  }
};

I operator+(I a, I b) {
  return {narrow(Wide(a.l)+b.l),narrow(Wide(a.h)+b.h)};
}
I operator-(I a, I b) {
  return {narrow(Wide(a.l)-b.h),narrow(Wide(a.h)-b.l)};
}
I operator-(I a) { return {narrow(-Wide(a.h)), narrow(-Wide(a.l))}; }

// C++ integer division truncates toward zero. For products of two int64
// values the extremal magnitude is 2^126, leaving room for adjustment.
Z round_up(Wide x) {
  return narrow(x >= 0 ? (x+unit-1) >> bits : -((-x) >> bits));
}
I operator*(I a, I b) {
  Wide u = Wide(a.l)*b.l, v = Wide(a.l)*b.h;
  Wide w = Wide(a.h)*b.l, z = Wide(a.h)*b.h;
  Wide lo = std::min(std::min(u,v),std::min(w,z));
  Wide hi = std::max(std::max(u,v),std::max(w,z));
  return {narrow(-Wide(round_up(-lo))), round_up(hi)};
}
I operator/(I a, int d) {
  assert(d > 0);
  return {a.l/d-(a.l%d < 0), a.h/d+(a.h%d > 0)};
}

// One real or imaginary column. The four endpoint widths are accumulated
// in a common Euclidean error budget via the triangle inequality.
struct State {
  I x,y;
  void center(Z &error) { x.center(error); y.center(error); }
};
struct Vector {
  State real, imag;
  Z error = 0;

  explicit Vector(const Pair &v)
      : real{I(v.a.x),I(v.b.x)}, imag{I(v.a.y),I(v.b.y)} {
    center(0);
  }

  void center(Z extra) {
    error = narrow(Wide(error)+extra);
    real.center(error);
    imag.center(error);
  }
  Z norm_bound() const {
    auto mag = [](I a) {
      assert(a.h == a.l);
      return a.l < 0 ? -Wide(a.l) : Wide(a.l);
    };
    return narrow(mag(real.x)+mag(real.y)+mag(imag.x)+mag(imag.y));
  }
  Pair mid() const {
    return {{scaled(real.x.l),scaled(imag.x.l)},
            {scaled(real.y.l),scaled(imag.y.l)}};
  }
};
