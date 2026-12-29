"""Outward-rounded checks of the harmonic shift and the finite moment.

All endpoints are integers in units 10^-24. No library transcendentals.
The quadrature and analytic radius estimates are in Appendix B.
"""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")

SCALE = 10**24


def ball(x, high=None):
    if isinstance(x, Interval):
        assert high is None
        return x
    if high is None:
        high = x
    assert isinstance(x, (int, F)) and isinstance(high, (int, F))
    return Interval((SCALE*x)//1, -((-SCALE*high)//1))


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert isinstance(lo, int) and isinstance(hi, int) and lo <= hi
        self.lo, self.hi = lo, hi

    def endpoints(self):
        return F(self.lo, SCALE), F(self.hi, SCALE)

    def widen(self, amount):
        u = ball(amount).hi
        assert u >= 0
        return Interval(self.lo-u, self.hi+u)

    def __add__(self, other):
        y = ball(other)
        return Interval(self.lo+y.lo, self.hi+y.hi)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        y = ball(other)
        z = (self.lo*y.lo, self.hi*y.lo, self.lo*y.hi, self.hi*y.hi)
        return Interval(min(z)//SCALE, -((-max(z))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        y = ball(other)
        assert y.lo*y.hi > 0
        reciprocal = Interval(SCALE**2//y.hi, -((-SCALE**2)//y.lo))
        return self*reciprocal

    def __rtruediv__(self, other):
        return ball(other)/self

    def __pow__(self, n):
        assert isinstance(n, int) and n >= 0
        out = ball(1)
        for _ in range(n):
            out = out*self
        return out

    def exp(self):
        assert -SCALE <= self.lo and self.hi <= SCALE
        out = ball(1)
        for n in range(24, 0, -1):
            out = 1+self*out/n
        return out.widen(F(3, factorial(25)))

    def log_small(self):
        # atanh series after range reduction to [1, 2].
        assert SCALE <= self.lo <= self.hi <= 2*SCALE
        y = (self-1)/(self+1)
        y2 = y*y
        out = ball(0)
        for j in range(53, 0, -2):
            out = F(1, j) + out*y2
        return (2*y*out).widen(F(3, 55*3**55))

    def log(self):
        assert self.lo > 0
        x, n = self, 0
        while x.hi > 2*SCALE:
            x, n = x/2, n+1
        while x.lo < SCALE:
            x, n = x*2, n-1
        return x.log_small() + n*LOG_TWO


LOG_TWO = ball(2).log_small()


def schwarzschild(z):
    """Integral of the regular part of [v/(1-exp(-v))]^4 divided by v^3."""
    assert 0 < z.lo <= z.hi < SCALE//2
    degree = 56
    t = [F(1)]
    for j in range(1, degree+1):
        t.append(-sum(t[j-k]*(-1)**k/factorial(k+1) for k in range(1, j+1)))
    for _ in range(2):
        t = [sum(t[k]*t[j-k] for k in range(j+1)) for j in range(degree+1)]
    assert t[:3] == [1, 2, F(11, 6)]
    value = sum(z**(j-2)*(t[j]/(j-2)) for j in range(3, degree+1))
    # Coefficients bounded by 256 from the unit circle.
    return value.widen(F(512, (degree-1)*2**(degree-1)))


def zeta6_derivative():
    n = 1024
    partial = -sum(ball(j).log()/j**6 for j in range(2, n+1))
    # Integral remainder for log(x)/x^6.
    tail = (ball(n).log()+F(1, 5))/(5*n**5)
    return partial + Interval(-tail.hi, 0)

def rates(x, c, lam):
    n = 2*x-3+4*c/x
    d = 4*x*x-(5+4*c)*x+12*c-8*c*c/x
    rc = -36-4*lam+40/x+16*(lam-3)*c/(x*x)
    rx = -16*x+8*(3+lam)-40*c/(x*x)-16*(lam-3)*c*c/x**3
    a = (rc/(x*rx)-n/d)/(x-1+c/x)
    assert a.lo > 0 and d.lo > 0
    return (1-n)/d, n/d, a


def arc(nodes, lam, weights, panels, degree):
    """Integrate z=mu*p, then z*(X exp(M))^4 dz along the optimal layer."""
    partial = [weights(F(i, degree)) for i in range(degree+1)]
    norm = max(sum(map(abs, w)) for w in partial)
    assert norm < 10
    q = F(100, 8*panels)
    err = (1+norm)*q**(degree+1)/(4*(1-q))
    rows = [[ball(w/(4*panels)) for w in row] for row in partial]

    def increments(data):
        return [sum(v*w for v, w in zip(data, row)) for row in rows]

    outer = -(1-1/nodes[0]).log()
    Z = M = J = ball(0)
    z = outer
    for i in range(panels):
        j = i*degree
        xs = nodes[j:j+degree+1]
        rates_i = [rates(x, ball(F(j+k, 4*panels*degree)), lam) for k, x in enumerate(xs)]
        dZ, dM, a = zip(*rates_i)
        dZ, dM = increments(dZ), increments(dM)
        dz = [ai*(Z+di).widen(2*err).exp() for ai, di in zip(a, dZ)]
        delta = increments(dz)
        values = [(z+di).widen(16*err) * (x*(M+mi).widen(2*err).exp())**4 * zi
                  for x, di, mi, zi in zip(xs, delta, dM, dz)]
        J += sum(v*w for v, w in zip(values, rows[-1]))
        Z, M, z = Z+dZ[-1], M+dM[-1], z+delta[-1]
    return outer, z.widen(16*err), J.widen(20000*err)


def enclose(xs, lambdas, weights, panels, degree, constants):
    nodes = [ball(lo, hi) for lo, hi in xs]
    assert len(nodes) == panels*degree+1
    pi, C, A, mu = [ball(*bounds) for bounds in constants]
    z0, z1, area = arc(nodes, ball(*lambdas), weights, panels, degree)
    p0, p1 = z0/mu, z1/mu
    u = 1/(A*(2*nodes[-1]-1))
    b = p1-u
    cp, cm = 2*mu, 4/A
    bp, bm = 11*mu**2/6, 6/A**2 + cm*b
    kappa = 5*(bp+bm)/21
    primitive = (p1*p1/2 + cm*p1 + bm*u.log() - (6*b/A**2+4/A**3)/u
                 - (4*b/A**3+1/A**4)/(2*u*u) - b/(3*A**4*u**3))
    moment = (mu**2*(area+schwarzschild(z0)) + 1+cp+cm
              - 1/(2*p0**2) - cp/p0 + bp*p0.log() - primitive)
    m, h = C/(2*pi**2), F(10, 21)
    d0 = h*(F(137, 60) - (2*pi).log() + zeta6_derivative()/(pi**6/945))
    rn = (17 + (22-4*pi**2/3)*h - 24*d0)/4
    opt = ((2*(moment-cp-cm)-4 + pi**2*(cp**2+cm**2-3*cp*cm)/12)*h
           + 2*(bp+bm)*(h-d0) - bm/6 + 9*cm**2/8
           + 7*pi*m*cm*(cp-cm)/8)/4
    return [v.endpoints() for v in (b, kappa, moment, rn, opt)]
