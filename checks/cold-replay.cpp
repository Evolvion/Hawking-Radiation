// Independent cold-branch replay. Arithmetic rounds outward on every interval.
// Build exactly as described in README.md, including the floating-point flags.
#pragma STDC FENV_ACCESS ON
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <cassert>
#include <cfenv>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <iostream>
#include <limits>
#include <map>
#include <vector>
using namespace std;
using Z = int64_t;
// Endpoints of a real interval. FE_UPWARD encloses the high endpoint.
// For the low endpoint we negate before computing, then negate back.
struct I {
    double l, h;
    I(double x = 0) : l(x), h(x) {}
    I(double x, double y) : l(x), h(y) {}
};
I operator-(I a) {
    return {-a.h, -a.l};
}
I operator+(I a, I b) {
    return {-((-a.l) - b.l), a.h + b.h};
}
I operator-(I a, I b) {
    return {-((-a.l) + b.h), a.h - b.l};
}
I operator*(I a, I b) {
    if (a.l >= 0) {
        if (b.l >= 0)
            return {-((-a.l) * b.l), a.h * b.h};
        if (b.h <= 0)
            return {-((-a.h) * b.l), a.l * b.h};
        return {-((-a.h) * b.l), a.h * b.h};
    }
    if (a.h <= 0)
        return (-a) * (-b);
    if (b.l >= 0)
        return {-((-a.l) * b.h), a.h * b.h};
    if (b.h <= 0)
        return {-((-a.h) * b.l), a.l * b.l};
    return {-max((-a.l) * b.h, (-a.h) * b.l), max(a.h * b.h, a.l * b.l)};
}
I operator/(I a, I b) {
    assert(b.l > 0);
    return a * I(-(-1. / b.h), 1. / b.l);
}
I rat(Z x, Z y = 1) {
    assert(abs(x) < (1LL << 53) && y > 0 && y < (1LL << 53));
    return I(double(x)) / I(double(y));
}
I rad(Z x) {
    return rat(x, 100000000);
}
I sq(I a) {
    return a * a;
}
I cb(I a) {
    return a * a * a;
}
I pow4(I a) {
    return sq(sq(a));
}
I mn(I a, I b) {
    return {min(a.l, b.l), min(a.h, b.h)};
}
I mx(I a, I b) {
    return {max(a.l, b.l), max(a.h, b.h)};
}
I rt(I a) {
    assert(a.l > 0);
    double x = sqrt(a.l), y = sqrt(a.h);
    I b(nextafter(x, 0.), nextafter(y, INFINITY));
    assert(b.l * b.l <= a.l && -((-b.h) * b.h) >= a.h);
    return b;
}
I eps(double e) {
    return {-e, e};
}
double mag(I a) {
    return max(abs(a.l), abs(a.h));
}
// Cartesian product of two intervals.
struct C {
    I r, i;
    C(I r = I(), I i = I()) : r(r), i(i) {}
};
C operator+(C a, C b) {
    return {a.r + b.r, a.i + b.i};
}
C operator-(C a, C b) {
    return {a.r - b.r, a.i - b.i};
}
C operator*(C a, C b) {
    return {a.r * b.r - a.i * b.i, a.r * b.i + a.i * b.r};
}
C operator*(C a, I b) {
    return {a.r * b, a.i * b};
}
C operator/(C a, I b) {
    return {a.r / b, a.i / b};
}
C operator/(C a, C b) {
    return (a * C(b.r, -b.i)) / (sq(b.r) + sq(b.i));
}
C one(I(1));
C exponential(C z) {
    // |z/256| <= 1/2. Error <= 2*(1/2)^19/19! < 1e-21.
    assert(mag(z.r) + mag(z.i) <= 128);
    z = z / I(256);
    C a = one;
    for (int n = 18; n >= 1; n--)
        a = one + z * a / I(n);
    a = a + C(eps(1e-21), eps(1e-21));
    for (int i = 0; i < 8; i++)
        a = a * a;
    return a;
}
I expr(I x) {
    return exponential(C(x)).r;
}
C logarithm(C a) {
    C w = (a - one) / (a + one), w2 = w * w;
    assert((sq(w.r) + sq(w.i)).h < .46);
    C s;
    for (int n = 111; n >= 1; n -= 2)
        s = C(rat(1, n)) + w2 * s;
    return w * s * I(2) + C(eps(1e-17), eps(1e-17));
}
vector<Z> getlist() {
    int n;
    cin >> n;
    assert(cin && n >= 2 && n < 2000);
    vector<Z> a(n);
    for (Z &x : a)
        cin >> x;
    assert(cin);
    return a;
}
// Radius grids in integer units of 10^-8. as and bs bracket the two
// crossings. rs partitions the controlled region, edges the Gaussian steps.
vector<Z> as, bs, rs, edges;
struct Dip {
    Z l, h;
    int n;
}; // speed threshold n/40
using Row = vector<int>;
map<vector<Z>, Row> dip_cache;
// Upper speeds (rounded to units of 10^-7) valid at every possible
// location of the dip, including locations inside a transfer panel.
const Row &envelope(Dip d) {
    auto key = vector<Z>{d.l, d.h, d.n};
    auto &r = dip_cache[key];
    if (!r.empty())
        return r;
    I depth = rat(40 - d.n, 40);
    for (size_t j = 1; j < edges.size(); ++j) {
        Z l = edges[j - 1], h = edges[j];
        I u(0);
        if (l < d.h) {
            I t = rat(l, d.h);
            u = mn(rt(I(1) - depth * sq(t)),
                   I(1) - I(3) * depth * sq(t) / (I(4) + I(2) * cb(t)));
        }
        if (h > d.l)
            u = mx(u, I(1) - depth * rat(d.l, h));
        assert(u.h > 0);
        r.push_back(min(10000000, int(ceil(u.h * 10000000))));
    }
    return r;
}
vector<Row> profiles;
void exclude(const vector<Dip> &ds) {
    Row r(edges.size() - 1, 10000000);
    for (auto d : ds) {
        auto &v = envelope(d);
        for (size_t j = 0; j < v.size(); j++)
            r[j] = min(r[j], v[j]);
    }
    profiles.push_back(std::move(r));
}
struct Mat {
    C a, b, c, d;
};
// Constant-speed transfer at k=6.5 (0.4 n + 2 i).
Mat matrix(Z l, Z h, int level, int n) {
    I delta = rad(h - l), beta = rat(h - l, h), D = beta * rat(h - l, l);
    I d = delta * I(13) / rat(level, 10000000);
    C z(-I(2) * d, rat(2 * n, 5) * d), E, H, J;
    if (mag(z.r) + mag(z.i) < 1) {
        J = one;
        for (int k = 22; k >= 3; k--)
            J = one + z * J / I(k);
        J = J / I(2) + C(eps(1e-21), eps(1e-21));
        H = one + z * J;
        E = one + z * H;
    } else {
        E = exponential(z);
        H = (E - one) / z;
        J = (H - one) / z;
    }
    C a = J * D, b = H * beta, c = (H - J) * D;
    return {one + a, a + b, c + b, E + c};
}
struct State {
    C a = one, b;
    double err = 0;
};
void center(I &v, double &e) {
    double u = (v.l + v.h) * .5;
    e += max(u - v.l, v.h - u);
    v = I(u);
}
void step(State &s, const Mat &m) {
    C a = m.a * s.a + m.b * s.b, b = m.c * s.a + m.d * s.b;
    double e = 0, f = 0;
    center(a.r, e);
    center(a.i, e);
    center(b.r, f);
    center(b.i, f);
    s.a = a;
    s.b = b;
    s.err += max(e, f);
}
void gaussian() {
    const size_t N = profiles.size(), J = edges.size() - 1;
    vector<I> costs(N);
    // Group repeated panel speeds for reuse of identical interval matrices.
    vector<Row> idx(J, Row(N)), levels(J);
    for (size_t j = 0; j < J; j++) {
        map<int, int> keys;
        for (size_t i = 0; i < N; i++) {
            int v = profiles[i][j];
            auto p = keys.emplace(v, int(keys.size()));
            idx[j][i] = p.first->second;
            if (p.second)
                levels[j].push_back(v);
        }
    }
    for (int n = 0; n < 15; ++n) {
        vector<State> state(N);
        for (size_t j = 0; j < J; j++) {
            vector<Mat> mats;
            mats.reserve(levels[j].size());
            for (int level : levels[j])
                mats.push_back(matrix(edges[j], edges[j + 1], level, n));
            for (size_t i = 0; i < N; i++)
                step(state[i], mats[idx[j][i]]);
        }
        I x = rat(2 * n, 5);
        C factor = exponential(C(I(4) - sq(x), -I(4) * x)) * rat(n ? 26 : 13, 5);
        for (size_t i = 0; i < N; i++) {
            auto &s = state[i];
            C a = s.a + (s.a + s.b) / C(I(520), -I(260) * x);
            // Bound each omitted complex error through all subsequent panels and flat tail.
            I e = eps(10 * s.err);
            costs[i] = costs[i] + (factor * logarithm(a + C(e, e))).r;
        }
    }
    double cost = 0;
    for (I c : costs) {
        assert(isfinite(c.h) && c.h >= c.l);
        cost = max(cost, c.h);
    }
    I clearance = rat(34333866, 1000000) - I(cost);
    printf("Gaussian tests %zu, largest cost upper %.12g, minimum clearance %.12g\n", N, cost,
           clearance.l);
    assert(clearance.l > rat(80008, 1000000).h);
}
// A reflecting-wall problem left over after the Gaussian tests.
// l <= a <= A, with certified floors v up to b. B is the upper
// endpoint of the outer crossing box. c0 and c2 have scale 1000.
struct Block {
    Z l, A, b, B;
    Row v;
    int c0, c2;
};
vector<Block> boxes;
void parse() {
    as = getlist();
    bs = getlist();
    rs = getlist();
    edges = getlist();
    assert(bs.back() == -1);
    bs.back() = 10000000000LL; // sentinel with no upper crossing
    for (auto a : {as, bs, rs, edges})
        for (size_t j = 1; j < a.size(); j++)
            assert(a[j] > a[j - 1]);
    assert(as.front() == 0 && as.back() == 15000000 && bs.front() == 68000000);
    assert(bs[bs.size() - 2] == 180000000 && rs.front() == 2700000 && rs.back() == 200000000);
    assert(find(rs.begin(), rs.end(), 15000000) != rs.end());
    assert(edges.front() == 880000 && edges.back() == 2000000000);
    exclude({{15000000, 15000000, 14}});
    Z last = 15000000;
    for (Z d : {30000000, 45000000, 55000000, 60000000, 65000000, 67000000, 68000000}) {
        exclude({{last, d, 4}});
        last = d;
    }
    for (size_t i = 1; i < bs.size(); i++)
        for (size_t j = 1; j < as.size(); j++) {
            Z b = bs[i - 1], B = bs[i], l = as[j - 1], A = as[j];
            vector<Dip> ds;
            if (l)
                ds.push_back({l, A, 14});
            if (i + 1 < bs.size())
                ds.push_back({b, B, 4});
            int n;
            cin >> n;
            assert(cin);
            // An exclusion is only accepted after gaussian() has verified it.
            if (n == -1) {
                exclude(ds);
                continue;
            }
            assert(n >= 1 && size_t(n) < rs.size() &&
                   (rs[n] >= B || size_t(n + 1) == rs.size()));
            Row v;
            Z cut = rs[n];
            for (int k = 0; k < n; k++) {
                int m;
                cin >> m;
                int base = rs[k] < 15000000 ? 14 : 3;
                assert(cin && m >= base && m < 40);
                if (m > base) {
                    auto d = ds;
                    d.push_back({rs[k], rs[k + 1], m});
                    exclude(d);
                }
                if (rs[k] >= 15000000 && m < 4)
                    cut = min(cut, rs[k]);
                v.push_back(max(4, m));
            }
            b = max(b, cut);
            int c0, c2;
            cin >> c0 >> c2;
            assert(cin);
            if (b >= B) {
                assert(!c0 && !c2);
                continue;
            }
            assert(c0 > 0 && c0 <= 250000 && c2 > 0 && c2 <= 13000 && A <= 4200000 &&
                   b <= rs.back());
            boxes.push_back({l, A, b, B, v, c0, c2});
        }
    cin >> ws;
    assert(cin.eof() && boxes.size() == 69 && profiles.size() == 5495);
}
struct Slab {
    Z r;
    I h, variation;
};
vector<Slab> floorplan(const Block &b) {
    vector<Slab> L{{b.l, rat(35, 100), 0}};
    for (size_t j = 0; j < b.v.size() && rs[j] < b.b; j++) {
        I s = rat(b.v[j], 40);
        if (rs[j] <= b.l)
            L[0].h = s;
        else
            L.push_back({rs[j], s, 0});
    }
    L.push_back({b.b, rat(1, 10), 0});
    // Use one speed on the first slab, extending past the possible wall.
    while (L[1].r < b.A) {
        L[0].h = mn(L[0].h, L[1].h);
        L.erase(L.begin() + 1);
    }
    // Integrate the lower bound on Psi - dot(Psi) - |dot(g)| against dR/R^2.
    // At each slab we also need the floor at 1.5 times the radius.
    I integral(0);
    for (int i = int(L.size()) - 1; i >= 0; --i) {
        if (L[i].r == 0)
            continue;
        if (i + 1 < int(L.size())) {
            I h = L[i].h, after(0);
            if (3 * L[i + 1].r <= 2 * b.b) {
                after = I(1);
                for (size_t j = i; j + 1 < L.size(); ++j) {
                    if (3 * L[i].r < 2 * L[j + 1].r && 2 * L[j].r < 3 * L[i + 1].r)
                        after = mn(after, L[j].h);
                }
            }
            I gain = mx((I(9) * h - I(2)) / I(5), (h + I(6) * mn(h, after)) / I(5));
            integral = integral + gain * (I(1) / rad(L[i].r) - I(1) / rad(L[i + 1].r));
        }
        L[i].variation = rat(121, 80) / rad(L[i].r) - integral;
    }
    return L;
}
struct TR {
    I c, s, j, w;
};
TR trig(I d) {
    // c=cos(d), s=sin(d), j=sinc(d), w=(c-j)/d, through index 18.
    // The next terms for 0<d<=2.81 are smaller than 1e-25.
    assert(d.l > 0 && d.h <= 2.81);
    I t(1), c(1), j(1), w(0), d2 = sq(d);
    for (int i = 1; i <= 18; i++) {
        t = -t * d2 / I((2 * i) * (2 * i + 1));
        c = c + I(2 * i + 1) * t;
        j = j + t;
        w = w + I(2 * i) * t / d;
    }
    c = c + eps(1e-24);
    j = j + eps(1e-24);
    w = w + eps(1e-24);
    return {c, d * j, j, w};
}
struct Pair {
    I u, v;
    double e = 0;
    void advance(I a, I b, I c, I d) {
        I x = a * u + b * v, y = c * u + d * v;
        center(x, e);
        center(y, e);
        u = x;
        v = y;
    }
};
// Real comparisons use the same contracting 2x2 transfer for the
// regular solution and its companion. Track accumulated center error
// separately to avoid dependency blowup when composing many steps.
struct Bound {
    I phi, T, Q;
};
int bins = 0;
Bound transfer(const Block &B, const vector<Slab> &L, I lo, I hi, I q, bool low) {
    Pair y{1, 0}, z{0, 0};
    I A = rad(B.A), l = rad(B.l), best(1e40);
    for (size_t i = 0; i < L.size(); i++) {
        auto [r0, h, variation] = L[i];
        I r = rad(r0);
        I phi = y.u + eps(y.e), zz = z.u + eps(z.e);
        if (phi.l <= 0)
            break;
        // A cut must lie to the right of every possible starting wall.
        if (r0 >= B.A) {
            I W = zz / phi;
            I T = I(1) / L[0].h + mx(l * W, A * W);
            if (low && i + 1 == L.size())
                return {phi, T, 0};
            if (!low) {
                I v = variation / lo, H(1e40);
                bool ok = false;
                if (v.h <= 31) {
                    H = expr(v);
                    ok = true;
                }
                if ((hi * r).h < 1.2) {
                    H = mn(H, sq(rat(323, 100) / (lo * r)));
                    ok = true;
                }
                if (ok) {
                    H = H / sq(lo * r * phi);
                    I x = hi * A, S = q + H * sq(x) / I(2);
                    I Q = sq(T) + H * (S + rt(sq(x * T) + sq(S)));
                    best = mn(best, Q);
                }
            }
        }
        if (i + 1 == L.size())
            break;
        I R = rad(L[i + 1].r), d = hi * rad(L[i + 1].r - r0) / h;
        if (d.h > 2.81)
            break;
        auto [c, s, j, w] = trig(d);
        I t = r / R, m = I(1) - t, aa = t * c + m * j, bb = t * s, cc = -bb + sq(m) * w,
          dd = t * (c - m * j);
        y.advance(aa, bb, cc, dd);
        if (!i) {
            // Initialize Z/R only at the end of the first slab. This
            // companion is singular at zero, even though its reduced Z is regular.
            I f = -c / (h * R);
            z = {f, s / (h * R) - f * h / (hi * R)};
        } else
            z.advance(aa, bb, cc, dd);
    }
    assert(!low && best.h < 1e35);
    return {0, 0, best};
}
struct Bin {
    I p, k, dmin, dmax, uleft, uright;
};
I mod(I k) {
    return sq(k) * (I(1) + sq(k) / I(50));
}
void real_checks() {
    vector<Bin> quadrature;
    I pi(3.141592653589792, 3.141592653589794);
    for (int i = 1; i <= 3200; i++) {
        I p = rat(i - 1, 100), k = rat(i, 100);
        quadrature.push_back({p, k, cb(p) / (expr(k) - I(1)),
                              i == 1 ? sq(k) : cb(k) / (expr(p) - I(1)), mod(p), mod(k)});
    }
    double slack = 1e40, worst = 1e40, minphi = 1, maxlambda = 0;
    for (const auto &b : boxes) {
        auto L = floorplan(b);
        I l = rad(b.l), A = rad(b.A), R = rad(b.b), c0 = rat(b.c0, 1000),
          c2 = rat(b.c2, 1000);
        assert((sq(A) * c2).h < .005);
        I q = rat(193, 1000);
        if (b.l)
            q = mn(q, sq(rat(876, 100000) / l));
        I k0 = rat(1, 5) / R;
        auto low = transfer(b, L, k0, k0, q, true);
        minphi = min(minphi, low.phi.l);
        maxlambda = max(maxlambda, (low.T * k0 * A + I(2) * q).h);
        assert(minphi > rat(538, 1000).h && maxlambda < rat(4, 10).l);
        assert(sq(low.T * k0).h < c0.l);
        for (I k = k0; k.l < 26;) {
            I hi = mn(26, k * rat(503, 500));
            auto m = transfer(b, L, k, hi, q, false);
            I gap = c0 + c2 * mod(k) - sq(hi) * m.Q;
            assert(gap.l > rat(1004, 10000).h);
            slack = min(slack, gap.l);
            bins++;
            k = hi;
        }
        // Pointwise lower bounds on the gain of the comparison measure
        // above one, divided by a. The tail and wall losses are deducted last.
        I gain(0);
        for (auto t : quadrature) {
            I x = t.k * A;
            I Y = x.h < 1.1 ? mn(rat(195, 100), rat(21, 10) - rat(12, 5) * x) : -x;
            I F = mn(t.p * Y, t.k * Y), M = c0 + c2 * t.uright;
            I v = F / (I(1) - l * F) - A * M;
            I pos = t.dmin / (I(1) + sq(A) * M),
              neg = t.dmax / (I(1) + sq(l) * (c0 + c2 * t.uleft));
            gain = gain + mn(v * pos, v * neg);
        }
        gain = gain * rat(15, 100) / pow4(pi) - rat(11, 100000);
        I margin = gain - rat(98, 100) / (cb(low.phi) * pow4(R)) - rat(15, 10000);
        assert(margin.l > rat(7918, 10000).h);
        if (margin.l < worst) {
            worst = margin.l;
            printf(
                "New minimum: a=(%.8g,%.8g), controlled cut %.9g, gain %.10g, loss %.10g\n",
                l.l, A.h, R.l, gain.l, (rat(98, 100) / (cb(low.phi) * pow4(R))).h);
        }
    }
    assert(bins == 58868);
    printf("Minimum wall bound %.12g, maximum damping input %.12g\n", minphi, maxlambda);
    printf("Boxes %zu, frequency bins %d, polynomial slack %.10g, gain per a %.10g\n",
           boxes.size(), bins, slack, worst);
}
int main() {
    static_assert(numeric_limits<double>::is_iec559 && numeric_limits<double>::digits == 53);
    assert(fesetround(FE_UPWARD) == 0);
    volatile double x = 1, y = 1e-20;
    assert(fegetround() == FE_UPWARD && x + y > 1 && -x - y == -1);
    // Exact 1/10 lies strictly between the two adjacent binary64 numbers.
    // Check division, multiplication and the same negation trick as in I.
    volatile double ten = 10, h = 0x1.999999999999ap-4;
    assert(x / ten == h && -(-x / ten) == 0x1.9999999999999p-4);
    assert(h * ten > 1 && -(-h * ten) == 1);
    parse();
    real_checks();
    fflush(stdout);
    gaussian();
}
