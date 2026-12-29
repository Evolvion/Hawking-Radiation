#ifdef NDEBUG
#error Assertions must be enabled
#endif
// Fixed-point interval check of the Schwarzschild Neumann comparison. Compile with assertions
// enabled.
#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdio>
using namespace std;
using Z = long long;
using W = __int128;
// Fixed-point endpoints represent the integer divided by Q. The largest
// endpoint is 32 Q. A product therefore fits in a signed 128-bit integer.
const Z Q = Z(1) << 54;
const Z big = Q * 32;
Z safe(W a) {
    assert(a >= -big && a <= big);
    return Z(a);
}
struct I {
    Z l, h;
    I(Z a, Z b) : l(a), h(b) { assert(a <= b && a >= -big && b <= big); }
    I(Z a) : I(a, a) {}
};
I operator+(I a, I b) {
    return I(a.l + b.l, a.h + b.h);
}
I operator-(I a, I b) {
    return I(a.l - b.h, a.h - b.l);
}
I operator*(I a, I b) {
    W w = W(a.l) * b.l, x = W(a.h) * b.h, y = W(a.l) * b.h, z = W(a.h) * b.l;
    return I(safe(min({w, x, y, z}) / Q - 1), safe(max({w, x, y, z}) / Q + 1));
}
I operator*(I a, int n) {
    assert(n >= 0);
    return I(safe(W(a.l) * n), safe(W(a.h) * n));
}
I operator/(I a, int n) {
    assert(n > 0);
    return I(a.l / n - 1, a.h / n + 1);
}
I frac(Z a, Z b) {
    assert(b > 0 && a >= 0);
    Z w = safe(W(a) * Q / b);
    return I(w, w + 1);
}
int main() {
    // x is the wall position. Choosing multiples of 20 makes m=13x/20 exact.
    Z ct = 0, st = 0, maxwidth = 0;
    double worst = 10, at = 0;
    for (Z x = 20 * (Q / 20000); x <= Q * 11 / 10; x += 20 * (x / 60000)) {
        Z t = x, m = x / 20 * 13, f = Q, w = 0, ns = 0;
        while (t < 4 * Q) {
            Z D = min(4 * Q - t, (t - m) / 8);
            assert(D > 0);
            I h = frac(D, t), d = frac(m, t), u = frac(D, t - m), v = I(t) * u;
            I a = f, b = w, c = 0, r = 0, p = 0, F = f, V = w;
            assert(W(f) * f + W(w) * w <= W(4) * Q * Q);
            // a,b are the current coefficients of (Phi, -Phi_v). Multiplication
            // of the differential system by z-m removes that denominator. The
            // remaining 1/z generates the geometric recurrence for p.
            for (int j = 1; j <= 28; j++) {
                p = b - h * p;
                I A = (I(0) - v * (b + h * r) - u * a * (j - 1)) / j;
                I B = (v * (a + h * c) - u * b * (j + 1) + u * d * p * 2) / j;
                F = F + A;
                V = V + B;
                c = a;
                r = b;
                a = A;
                b = B;
            }
            f = (F.l + F.h) / 2;
            w = (V.l + V.h) / 2;
            maxwidth = max({maxwidth, F.h - F.l, V.h - V.l});
            assert(maxwidth <= 10000);
            t += D;
            ns++;
        }
        // Energy at z=4, with the factor 1/(1-m/32) covering the infinite tail.
        I a = I(f) * 4, b = (I(Q) - frac(m, 4 * Q)) * I(f) - I(w) * 4;
        I E = (a * a + b * b) * frac(32 * Q, 32 * Q - m);
        I Y = x <= Q / 16 ? frac(195, 100) : frac(21, 10) - I(x) * 12 / 5;
        I gap = I(Q) - E - I(x) * Y - frac(1, 10000000);
        assert(W(gap.l) * 1000 >= W(74) * x);
        if (double(gap.l) / x < worst) {
            worst = double(gap.l) / x;
            at = double(x) / Q;
        }
        st = max(st, ns);
        ct++;
    }
    assert(ct == 21013 && st <= 100);
    printf("checked %lld samples, max steps %lld, max width %lld, worst %.10g at %.10g\n", ct,
           st, maxwidth, worst, at);
}
