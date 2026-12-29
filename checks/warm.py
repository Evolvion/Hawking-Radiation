"""Verify the spherical luminosity bounds and the fixed-temperature dipole gap.

Run with Python 3.9 or later, without optimization. Only the standard library
is used. A triple (x,y,r) represents the closed complex l1 ball of radius r/S
centered at (x+iy)/S. All decisions use integers. Decimals are for display.
The variable t is 10000 times tau, the dimensionless horizon temperature.
"""
if not __debug__:
    raise RuntimeError('Run without -O to enable all checks.')
from math import isqrt
S = 1 << 112
Z = (0, 0, 0)
I = (S, 0, 0)


def rat(x, y=1):
    return (S * x // y, 0, 1)


def add(a, b):
    return (a[0] + b[0], a[1] + b[1], a[2] + b[2])


def neg(a):
    return (-a[0], -a[1], a[2])


def sub(a, b):
    return (a[0] - b[0], a[1] - b[1], a[2] + b[2])


def mul(a, b):
    x, y, r = a
    u, v, s = b
    return ((x * u - y * v) // S, (x * v + y * u) // S,
            ((abs(x) + abs(y) + r) * s + (abs(u) + abs(v)) * r) // S + 3)


def quot(a, b):
    return (a[0] // b, a[1] // b, a[2] // b + 3)


def inv(a):
    # The l1 inversion error is bounded by 2r/(m(m-r)) for m=max(|x|,|y|).
    x, y, r = a
    m = max(abs(x), abs(y))
    d = x * x + y * y
    assert m > r
    return (x * S * S // d, -y * S * S // d, 2 * r * S * S // (m * (m - r)) + 3)


def div(a, b):
    return mul(a, inv(b))


def ex(a):
    # At Re z <= -65 use 2 exp(-65) < 2^-91. Otherwise use a Taylor series
    # at norm <= 1/8 with tail bounded by 2 (1/8)^23 / 23! < 1/S.
    x, y, r = a
    if x + r <= -65 * S:
        return (0, 0, 1 << 21)
    n = 0
    while sum(map(abs, a)) > S // 8:
        a = quot(a, 2)
        n += 1
    v = I
    for k in range(22, 0, -1):
        v = add(I, quot(mul(v, a), k))
    v = (v[0], v[1], v[2] + 1)
    for i in range(n):
        v = mul(v, v)
    return v


def series(a, sign):
    # Use atan or atanh with a geometric remainder below 2/S.
    assert sum(map(abs, a)) <= S // 2 + 2
    y = mul(a, a)
    y = y if sign > 0 else neg(y)
    v = Z
    for k in range(121, 0, -2):
        v = add(rat(1, k), mul(y, v))
    return add(mul(a, v), (0, 0, 2))
pi = sub(mul(rat(16), series(rat(1, 5), -1)), mul(rat(4), series(rat(1, 239), -1)))
sq = isqrt(S * pi[0])
sqrtpi = (sq, 0, pi[2] + 1)
ln2 = mul(rat(2), series(rat(1, 3), 1))


def lnr(x, y):
    assert x > 0 and y > 0
    k = 0
    while x < y:
        x *= 2
        k -= 1
    while x >= 2 * y:
        y *= 2
        k += 1
    return add(mul(rat(k), ln2), mul(rat(2), series(rat(x - y, x + y), 1)))


def angle(y, x):
    if y < 0:
        return neg(angle(-y, x))
    if y > x:
        return sub(quot(pi, 2), angle(x, y))
    if 2 * y > x:
        return add(quot(pi, 4), series(rat(y - x, y + x), -1))
    return series(rat(y, x), -1)


def clog(a):
    x, y, r = a
    m = max(abs(x), abs(y))
    assert x > r and m > r, (x / S, y / S, r / S)
    u, _, s = quot(lnr(x * x + y * y, S * S), 2)
    v, _, t = angle(y, x)
    return (u, v, s + t + 2 * r * S // (m - r) + 1)


def crit(t, cold=False):
    # Lower endpoint of the critical cost in the Jensen bound. Use the
    # cubic Taylor lower bound on the Gaussian for the thermal correction.
    squared = 169 if cold else 225
    B = rat(88, 10000) if cold else div(rat(t, 40000), pi)
    W = mul(rat(13 if cold else 15, 4), sqrtpi)
    p2 = mul(pi, pi)
    p4 = mul(p2, p2)
    p6 = mul(p4, p2)
    p8 = mul(p4, p4)
    L = sub(add(sub(quot(p2, 6), mul(p4, rat(8, 90 * squared))),
                mul(p6, rat(12 * 16, 945 * squared ** 2))),
            mul(p8, rat(120 * 64, 9450 * squared ** 3)))
    l = clog(div(mul(W, rat(195 if cold else 225, 16)), mul(p4, mul(B, B))))
    Q = sub(add(mul(W, add(l, rat(1000000 - 577216, 2000000))), L), rat(squared, 8))
    return Q


def plan(t, n=384):
    # Uniform mesh in u=1-1/r. Evaluate upper speed at each right endpoint.
    # The last interval is the flat continuation. dz is the optical width.
    B = div(rat(t, 40000), pi)
    items = []
    for j in range(1, n):
        m = n - j
        if 4 * j <= 3 * n:
            top = 8 * 10000 * j * j + 8 * t * j * m + t * max(3 * j - n, 0) ** 2
            bot = 8 * 10000 * n * n
        else:
            top = 32 * 10000 * n - (56 * 10000 - 49 * t) * m
            bot = 32 * 10000 * n
        top = min(top, j * (bot // n))
        dz = mul(B, rat(n * bot, m * (m + 1) * top))
        items.append((dz, rat(1, m * (m + 1)), rat(1, m + 1)))
    return (items, mul(rat(n), B))


def cost(t, n=384):
    # Shift the integration line by 2i with width 7.5 and step 0.4.
    # Double the real contributions from the 14 positive nodes by symmetry.
    rows, L = plan(t, n)
    total = Z
    for j in range(15):
        z = (S * 2 * j // 5, 2 * S, 1)
        o = (30 * S, -6 * j * S, 0)
        a = I
        b = Z
        for dz, D, beta in rows:
            w = mul(o, dz)
            q = inv(w)
            f = ex(neg(w))
            h = mul(sub(I, f), q)
            j1 = mul(sub(I, h), q)
            d = mul(D, add(a, b))
            bh = mul(beta, h)
            a, b = (add(a, add(mul(j1, d), mul(bh, b))),
                    add(mul(f, b), add(mul(sub(h, j1), d), mul(bh, a))))
        amp = add(a, div(add(a, b), mul(o, L)))
        u = mul(ex(neg(mul(z, z))), clog(amp))
        total = add(total, mul(rat(6 if j else 3), u))
    return total


def lower(x):
    return x[0] - x[2]


def upper(x):
    return x[0] + x[2]


def analytic_constants(cold=False):
    # H_n - log(n) - gamma exceeds 1/(2(n+1)) by the logarithmic series.
    # Include the two contour bounds and the omitted tail in the error.
    h = Z
    for j in range(1, 2049):
        h = add(h, rat(1, j))
    assert upper(sub(sub(h, lnr(2048, 1)), rat(1, 4098))) * 1000000 < 577216 * S
    b = rat(88, 10000) if cold else div(rat(11, 400), pi)
    width = 13 if cold else 15

    def M(v):
        return clog(add(I, inv(mul(rat(width), mul(b, v)))))
    assert upper(M(rat(2))) < lower(pi)
    disc = Z
    for v, d in [(rat(1, 10), rat(19, 10)), (rat(6), rat(4))]:
        term = div(mul(ex(mul(v, v)), M(v)), sub(ex(mul(rat(5), mul(pi, d))), I))
        disc = add(disc, term)
    tail = div(mul(ex(rat(-684, 25)), M(rat(2))), rat(28, 5))
    error = mul(rat(width, 2), add(mul(sqrtpi, disc), tail))
    assert upper(error) * 10 ** 12 < 34 * S
    return error


def partial_wave_bound(t, y, degree):
    """Thermal tangent with the sharp logarithmic budget, including multiplicity."""
    p2 = mul(pi, pi)
    budget = div(mul(p2, add(rat(2 + 6 * degree * (degree + 1)), t)), mul(rat(3), t))
    margin = sub(add(quot(mul(y, y), 2), rat(1638, 1000)), budget)
    factor = add(mul(y, margin), add(y, I))
    numerator = mul(rat(60 * (2 * degree + 1)), mul(factor, ex(neg(y))))
    return div(numerator, mul(p2, mul(t, t)))


def hot():
    # The sharp trace bound permits a single tangent on [0.65, 1].
    # Once the positive denominator is cleared the surplus is concave.
    p2 = mul(pi, pi)
    y = rat(26, 5)
    ey = ex(neg(y))
    assert lower(sub(quot(p2, 6), div(ey, sub(I, ey)))) * 1000 > 1638 * S
    assert lower(mul(mul(rat(120), y), ey)) * 100 > 344 * S
    for t in (rat(13, 20), I):
        result = partial_wave_bound(t, y, 0)
        assert lower(result) * 100 > 113 * S
        print('hot endpoint', t[0] / S, 'tangent', y[0] / S, 'ratio', lower(result) / S)

    # Apply the same inequality to the minimizing transmission in Corollary 1.
    y = rat(113, 10)
    assert upper(pi) * 1000000 < 3141593 * S
    assert upper(ex(y)) < 80822 * S
    assert lower(sub(quot(p2, 6), rat(1, 147))) * 1000 > 1638 * S
    gap = partial_wave_bound(rat(9, 10), y, 1)
    assert lower(gap) * 1000 > 38 * S
    assert lower(gap) * 10**9 > 30000 * 1262 * S
    print('dipole gap at tau=0.9', 'tangent', y[0] / S, 'lower bound', lower(gap) / S)


def main():
    cold_limit = lower(crit(0, True)) - upper(analytic_constants(True))
    assert cold_limit * 1000000 > 34333866 * S
    print('cold critical cost after quadrature', cold_limit / S)
    error = analytic_constants()
    width = upper(mul(rat(15, 4), sqrtpi))
    t = 1100
    count = 0
    worst = None
    print('tau_lower_x10000 tau_upper_x10000 cost critical gap')
    # At every step, take the largest certified upper endpoint on the grid.
    while t < 6500:
        C = cost(t, 384)
        b, until = (t, 6501)
        while until - b > 1:
            j = (b + until) // 2
            gap = lower(crit(j)) - upper(C) - upper(error)
            if gap * 80000 > j * width:
                b = j
            else:
                until = j
        assert t < b <= 6500
        D = crit(b)
        gap = lower(D) - upper(C) - upper(error)
        excess = gap * 80000 - b * width
        assert excess > 0
        count += 1
        if worst is None or excess < worst[0]:
            worst = (excess, t, b)
        print(t, b, upper(C) / S, lower(D) / S, gap / S)
        t = b
    print('warm intervals', count, 'minimum log margin beyond tau/8',
          worst[0] / (80000 * width), 'at', worst[1:])
    print('quadrature error bound', upper(error) / S)
    hot()


if __name__ == '__main__':
    main()
