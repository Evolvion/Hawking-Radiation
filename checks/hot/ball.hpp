// Real-ball arithmetic for the thermal interpolation and integration.
#pragma once
#ifdef NDEBUG
#error Assertions are part of the proof.
#endif
#include <flint/arb.h>
#include <cassert>
#include <cstdint>
#include <algorithm>
#include <array>
#include <vector>
#include <cstdio>

constexpr slong precision = 256;

struct B {
  arb_t x;
  B() { arb_init(x); }
  B(int v) : B() { arb_set_si(x, v); }
  B(const B &v) : B() { arb_set(x, v.x); }
  B(B &&v) noexcept : B() { arb_swap(x, v.x); }
  ~B() { arb_clear(x); }
  B &operator=(B v) noexcept {
    arb_swap(x, v.x);
    return *this;
  }

  B &operator+=(const B &a) { arb_add(x, x, a.x, precision); return *this; }
  B &operator-=(const B &a) { arb_sub(x, x, a.x, precision); return *this; }
  void addmul(const B &a, const B &b) { arb_addmul(x, a.x, b.x, precision); }
  void submul(const B &a, const B &b) { arb_submul(x, a.x, b.x, precision); }
  void inflate(const B &a) {
    assert(arb_is_nonnegative(a.x));
    arb_add_error(x, a.x);
  }
  void print(int n = 20) const { arb_printn(x, n, 0); }
  B midpoint() const {
    B y; arb_get_mid_arb(y.x,x); return y;
  }
  B radius() const {
    B y; arb_get_rad_arb(y.x,x); return y;
  }
};

B operator+(const B &a, const B &b) {
  B c; arb_add(c.x, a.x, b.x, precision); return c;
}
B operator-(const B &a, const B &b) {
  B c; arb_sub(c.x, a.x, b.x, precision); return c;
}
B operator-(const B &a) {
  B c; arb_neg(c.x, a.x); return c;
}
B operator*(const B &a, const B &b) {
  B c; arb_mul(c.x, a.x, b.x, precision); return c;
}
B operator/(const B &a, const B &b) {
  assert(!arb_contains_zero(b.x));
  B c; arb_div(c.x, a.x, b.x, precision); return c;
}
bool operator<(const B &a, const B &b) { return arb_lt(a.x, b.x); }
bool operator>(const B &a, const B &b) { return arb_gt(a.x, b.x); }

B abs(const B &a) { B b; arb_abs(b.x, a.x); return b; }
B expm1(const B &a) { B b; arb_expm1(b.x, a.x, precision); return b; }
B sqrt(const B &a) { B b; arb_sqrt(b.x, a.x, precision); return b; }
B power(const B &a, ulong n) { B b; arb_pow_ui(b.x, a.x, n, precision); return b; }
B cospi(const B &a) { B b; arb_cos_pi(b.x, a.x, precision); return b; }
B pi() { B b; arb_const_pi(b.x, precision); return b; }

struct C {
  B x, y;
};
C operator+(C a, C b) { return {a.x + b.x, a.y + b.y}; }
C operator-(C a, C b) { return {a.x - b.x, a.y - b.y}; }
C operator*(C a, B b) { return {a.x * b, a.y * b}; }
C operator*(C a, C b) { return {a.x * b.x - a.y * b.y, a.x * b.y + a.y * b.x}; }
C operator/(C a, C b) {
  return (a * C{b.x, -b.y}) * (B(1) / (b.x * b.x + b.y * b.y));
}
C rot(C a) { return {-a.y, a.x}; }

struct Pair { C a, b; };
