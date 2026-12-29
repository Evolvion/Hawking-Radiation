#!/usr/bin/env python3
"""Rational enclosures for the cold variational constant.

All decisions use integers or fractions. The manuscript proves the
real-root bounds and the holomorphic extension used for quadrature.
The decimal strings below are rounded outwards, including final digits.
"""
from fractions import Fraction as F
from math import factorial

from quadratic import ball, enclose

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")

PANELS, DEGREE = 512, 10
N = PANELS * DEGREE
S = 10**21
LAM = 10**14
LO, HI = 60109686576183, 60109686576184


def atan_inv(n):
    v = sum(F((-1)**j, n**(2*j+1)*(2*j+1)) for j in range(24))
    return v, v + F(1, n**49*49)


def constants():
    a, b = atan_inv(5)
    c, d = atan_inv(239)
    pl, ph = 16*a-4*d, 16*b-4*c
    size, scale = 20000, 10**27
    partial = sum(scale//n**5 for n in range(1, size+1))
    zl = F(partial, scale) + F(1, 4*(size+1)**4)
    zh = F(partial+size, scale) + F(1, 4*size**4)
    cl, ch = 360*zl/ph**3, 360*zh/pl**3
    return (pl, ph), (cl, ch), (12*pl-2*ch, 12*ph-2*cl)


def neg_exp(x):
    """Enclose exp(-x) by consecutive alternating partial sums."""
    assert 0 < x < 1
    v = sum((-x)**j/factorial(j) for j in range(21))
    return v-x**21/factorial(21), v


def weights(end=F(1)):
    """Integrate the equispaced Lagrange basis from zero through end."""
    weights = []
    for j in range(DEGREE+1):
        p = [F(1)]
        for k in range(DEGREE+1):
            if k == j:
                continue
            q = [F(0)]*(len(p)+1)
            for i, t in enumerate(p):
                q[i] -= t*k/(j-k)
                q[i+1] += t*DEGREE/(j-k)
            p = q
        weights.append(sum(v*end**(i+1)/(i+1) for i, v in enumerate(p)))
    for m in range(DEGREE+1):
        assert sum(w*F(i, DEGREE)**m for i, w in enumerate(weights)) == end**(m+1)/(m+1)
    return weights


def root(lam, j):
    """Return left endpoint x/S of a width-1/S bracket at c=j/(4N)."""
    d = 4*N
    # S^4 LAM d^2 times x_real^2 R(x_real,c), in descending powers of x.
    a = -8*LAM*d*d
    b = 8*(3*LAM+lam)*S*d*d
    c = (-5*(3*LAM+lam)*d-(36*LAM+4*lam)*j)*S**2*d
    e = 40*LAM*j*d*S**3
    f = 8*(lam-3*LAM)*j*j*S**4

    def sign(x):
        return (((a*x+b)*x+c)*x+e)*x+f

    lo, hi = 23*S//10, 29*S//10
    assert sign(lo) > 0 > sign(hi)
    while hi-lo > 1:
        x = (lo+hi)//2
        if sign(x) >= 0:
            lo = x
        else:
            hi = x
    assert sign(lo) >= 0 > sign(hi)
    return F(lo, S)


def integrate(lam):
    local = weights()
    total = sum(map(abs, local))
    assert total < 4
    q = F(100, 8*PANELS)  # half panel width / analytic radius .01
    error = ((1+total)*2*q**(DEGREE+1)/(1-q)+total*3/S)/4
    assert error < F(1, 10**17)

    acc_k, acc_g = 0, 0
    for j in range(N+1):
        x, c = root(lam, j), F(j, 4*N)
        n = 2*x-3+4*c/x
        d = 4*x*x-(5+4*c)*x+12*c-8*c*c/x
        assert d >= F(966, 100)
        # Both x-derivatives have absolute value <2. Truncation adds 1/S.
        k = (S*(n-F(lam, LAM)))//d
        g = S//d
        weight = local[j % DEGREE] if j < N else 0
        if j and j % DEGREE == 0:
            weight += local[-1]
        acc_k += weight*k
        acc_g += weight*g
    k, g = acc_k/(4*PANELS*S), acc_g/(4*PANELS*S)
    return (k-error, k+error), (g-error, g+error)


def interval(name, pair, digits=14):
    lo, hi = pair
    assert lo <= hi
    scale = 10**digits

    def decimal(n):
        prefix = "-" if n<0 else ""
        return f"{prefix}{abs(n)//scale}.{abs(n)%scale:0{digits}d}"

    print(f"{name:20s} [{decimal((lo*scale)//1)}, {decimal(-((-hi*scale)//1))}]")


def spectral_width(pi, C, A, mu):
    """Enclose the two Planck quartiles and the change in their ratio."""
    I, mean = pi**4/15, C/pi

    def tails(x):
        # Integrate k^j/(exp(k)-1) on [x,infinity) for j=3,4,5.
        # The omitted terms are at most 11000 * sum_{n>32} 7^(-n).
        assert F(2) <= x.endpoints()[0] <= x.endpoints()[1] <= F(5)
        z = (-x/8).exp()**8
        power = ball(1)
        third = fourth = fifth = ball(0)
        x2, x3, x4, x5 = x**2, x**3, x**4, x**5
        for n in range(1, 33):
            power *= z
            term = (x3+3*(x2+2*(x+F(1,n))/n)/n)/n
            third += power*term
            term = (x4+4*term)/n
            fourth += power*term
            fifth += power*(x5+5*term)/n
        err = F(11000, 6*7**32)
        return third.widen(err), fourth.widen(err), fifth.widen(err), z

    def quantile(fraction):
        target = (1-fraction)*I
        a, b = F(2), F(5)
        assert tails(ball(a))[0].lo > target.hi
        assert tails(ball(b))[0].hi < target.lo
        for _ in range(49):
            mid = (a+b)/2
            diff = tails(ball(mid))[0]-target
            assert diff.lo*diff.hi > 0
            if diff.lo > 0:
                a = mid
            else:
                b = mid
        x = ball(a,b)
        _, fourth, fifth, z = tails(x)
        factor = (1-z)/(z*x**4)
        R = (fourth-mean*target)*factor
        R2 = (fifth/(40*pi**2/21)-target)*factor
        return x, R, R2

    x, rx, sx = quantile(F(1,4))
    y, ry, sy = quantile(F(3,4))
    change = (2/A-mu)*(rx-ry)/4
    return x, y, y/x, change, sy-sx


def main():
    (pl, ph), (cl, ch), (hl, hh) = constants()
    endpoints = []
    for p in (LO, HI):
        lam = F(p, LAM)
        (kl, kh), (gl, gh) = integrate(p)
        fl = 2*lam*cl*neg_exp(kh+(1+lam)*gh)[0]-hh
        fh = 2*lam*ch*neg_exp(kl+(1+lam)*gl)[1]-hl
        interval("root residual", (fl, fh), 18)
        assert fh < 0 if p == LO else fl > 0
        endpoints.append(((kl, kh), (gl, gh)))

    # K and G decrease in lambda. X increases in lambda.
    kl, kh = endpoints[1][0][0], endpoints[0][0][1]
    gl, gh = endpoints[1][1][0], endpoints[0][1][1]
    lo, hi = F(LO, LAM), F(HI, LAM)
    al, ah = neg_exp(gh)[0], neg_exp(gl)[1]
    ml, mh = 2*neg_exp(kh+hi*gh)[0], 2*neg_exp(kl+lo*gl)[1]
    rl, rh = 2*root(LO, N), 2*(root(HI, N)+F(1,S))
    sl, sh = ml*root(LO, 0), mh*(root(HI, 0)+F(1,S))
    ll, lh = cl*ml+hl/ah, ch*mh+hh/al
    tl, th = ll/(4*ph), lh/(4*pl)
    assert F("2.939877222804") < tl < th < F("2.939877222805")
    x, y, w, dw, log_factor = spectral_width(
        ball(pl,ph), ball(cl,ch), ball(al,ah), ball(ml,mh))
    lower, upper, width, change = [v.endpoints() for v in (x, y, w, dw)]
    nodes = [(root(LO,j), root(HI,j)+F(1,S)) for j in range(N+1)]
    shift, logarithm, moment, rn, opt = enclose(
        nodes, (lo, hi), weights, PANELS, DEGREE, [(pl, ph), (cl, ch), (al, ah), (ml, mh)]
    )
    width_log_rn = (F(20,7)*log_factor).endpoints()
    width_log_opt = (ball(*logarithm)*log_factor).endpoints()
    for (low, high), (start, end) in [
        (log_factor.endpoints(), ("0.12047086075790", "0.12047086075798")),
        (width_log_rn, ("0.34420245930", "0.34420245932")),
        (width_log_opt, ("0.37133294783", "0.37133294786")),
        (width, ("2.12185111166573", "2.12185111166575")),
        (change, ("0.00206207667716", "0.00206207667717")),
        (shift, ("-0.00240569361071", "-0.00240569361069")),
        (logarithm, ("3.08234659822741", "3.08234659822744")),
        (moment, ("10.63430904115159", "10.63430904115559")),
        (rn, ("4.06580603759746", "4.06580603759747")),
        (opt, ("4.39597373841765", "4.39597373841864")),
    ]:
        assert F(start) <= low <= high <= F(end)
    for title, pair in [("lambda", (lo,hi)), ("K", (kl,kh)), ("G", (gl,gh)),
                        ("A0", (al,ah)), ("mu", (ml,mh)), ("layer start", (rl,rh)),
                        ("layer end", (sl,sh)), ("slope in t", (ll,lh)),
                        ("slope in tau", (tl,th)), ("harmonic shift", shift),
                        ("log coefficient", logarithm), ("moment", moment),
                        ("gamma RN", rn), ("gamma optimum", opt),
                        ("Planck Q25", lower), ("Planck Q75", upper),
                        ("quartile ratio", width), ("ratio slope", change),
                        ("ratio log RN", width_log_rn), ("ratio log optimum", width_log_opt),
                        ("decrease in %", (100*(1-th/3),100*(1-tl/3)))]:
        interval(title,pair)


if __name__ == "__main__":
    main()
