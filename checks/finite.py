"""Numerical checks of the finite tau^2 coefficient. Standard library only."""
from math import exp, expm1, log, log1p, pi, fsum, sinh, tanh, factorial

from csv import DictReader
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run without -O to enable all checks.")

EULER = 0.57721566490153286
ZETA5 = fsum(j**-5 for j in range(1, 8193))
ZETA6P = -fsum(log(j)/j**6 for j in range(1, 4097))
M1 = 180 * ZETA5 / pi**5   # <a>, a=k/(2*pi)
M2 = 10/21                 # <a^2>
LOG = M2 * (137/60 - log(2*pi) + ZETA6P/(pi**6/945))


def rates(c):
    """Return X, G', M' and -(log r)'/(X f), where M = log(L/mu)."""
    lam = 0.6010968657618356
    x = 2.5
    for _ in range(10):
        R = (-8*x*x + (3+lam)*(8*x-5) + c*(-36-4*lam+40/x)
             + 8*(lam-3)*(c/x)**2)
        Rx = -16*x + 8*(3+lam) - 40*c/x**2 - 16*(lam-3)*c*c/x**3
        if abs(R) < 3e-14:
            break
        x -= R/Rx
    assert 2.3 < x < 2.9 and abs(R) < 3e-14
    Rc = -36 - 4*lam + 40/x + 16*(lam-3)*c/x**2
    N = 2*x - 3 + 4*c/x
    D = 4*x*x - (5+4*c)*x + 12*c - 8*c*c/x
    f = 1 - 1/x + c/x**2
    return x, 1/D, N/D, (Rc/(x*Rx) - N/D)/(x*f)


def schwarzschild(z, order=24):
    # Integral from 0 to z of [(v/(1-exp(-v)))^4-1-2v-11v^2/6]/v^3.
    # Use the Taylor series for the reciprocal to avoid subtracting tails.
    t = [1.]
    for j in range(1, order+1):
        t.append(-fsum(t[j-k]*(-1)**k/factorial(k+1) for k in range(1, j+1)))
    for _ in range(2):
        t = [fsum(t[k]*t[j-k] for k in range(j+1)) for j in range(order+1)]
    return fsum(t[j]*z**(j-2)/(j-2) for j in range(3, order+1))


def arc(n):
    """Return limiting A, mu, b, nu and the two residual moments combined."""
    h = .25/n
    # Integrate the quadratic interpolant over half, then all, of a panel.
    def values(start, d):
        a, b, c = d
        return start, start+h*(5*a+8*b-c)/24, start+h*(a+4*b+c)/6

    z0 = -log1p(-1/rates(0)[0])
    G = M = J = 0.
    z = z0
    for i in range(n):
        X, dg, dm, dz0 = zip(*(rates(h*(i+j)) for j in (0, .5, 1)))
        gs, ms = values(G, dg), values(M, dm)
        dz = [d*exp(g-m) for g,m,d in zip(gs,ms,dz0)]  # z=mu*p
        zs = values(z, dz)
        integrand = [p*(x*exp(m))**4*d for p,x,m,d in zip(zs,X,ms,dz)]
        J = values(J, integrand)[-1]  # integral p*r^4 dp / mu^2
        G, M, z = gs[-1], ms[-1], zs[-1]
    A, mu = exp(-G), 2*exp(-M)
    po, p = z0/mu, z/mu
    b = p-1/(A*(2*X[-1]-1))
    alpha, beta = 2*mu, 4/A
    Bp, Bm = 11*mu**2/6, 6/A**2 + beta*b
    # A primitive of p*r(p)^4 on the extremal core.
    u = p-b
    F = (p*p/2 + beta*p + Bm*log(u) - (6*b/A**2+4/A**3)/u
         - (4*b/A**3+1/A**4)/(2*u*u) - b/(3*A**4*u**3))
    residual = (mu**2*(J+schwarzschild(z0)) + 1+alpha+beta
                - 1/(2*po**2) - alpha/po + Bp*log(po) - F)
    return A, mu, b, 0, residual


def coefficients(geometry):
    A, mu, b, nu, residual = geometry
    alpha, beta = 2*mu, 4/A
    Bp, Bm = 11*mu**2/6-4*nu/3, 6/A**2+beta*b
    mass_rate = -mu/(2*A)
    constant = 2*(residual-alpha-beta)-4
    return alpha, beta, Bp, Bm, mass_rate, constant


def averaged(geometry):
    """Closed thermal averages for both families, where mu' = -alpha*beta/16."""
    alpha, beta, Bp, Bm, _, constant = coefficients(geometry)
    return ((constant + pi**2*(alpha**2+beta**2-3*alpha*beta)/12)*M2
            + 2*(Bp+Bm)*(M2-LOG) - Bm/6 + 9*beta**2/8
            + 7*pi*M1*beta*(alpha-beta)/8)/4


def digamma(a):
    # d(a) = Euler + Re psi(1+ia) by recurrence and asymptotic expansion.
    z = 24+1j*a
    w = 1/(z*z)
    tail = w*(1/12+w*(-1/120+w*(1/252+w*(-1/240+w*(1/132-w*691/32760)))))
    return EULER + log(abs(z)) - (1/(2*z)+tail).real - fsum(
        j/(j*j+a*a) for j in range(1,24))


def direct(geometry, n):
    """Integrate the finite part pointwise before applying thermal identities."""
    alpha, beta, Bp, Bm, mass_rate, constant = coefficients(geometry)
    A, mu, b, nu, residual = geometry
    def integrand(k):
        a = k/(2*pi)
        S = (pi/tanh(k/2)-1/a)/2
        outer = 2*Bp*(1-EULER-log(a))
        inner = 2*Bm*(1-digamma(a)-S/a) + 2*beta*b*S/a
        cross = alpha*beta*pi*S/2
        quadratic = ((alpha**2+beta**2)*pi**2/12
                     + beta**2*((pi*a/sinh(pi*a))**2-1)/(4*a*a))
        finite = (pi*mass_rate*a/2 +
                  a*a/4*(constant+outer+inner+cross+quadratic))
        return 15*k**3/expm1(k)/pi**4*finite
    h = 56/n
    return h/3*fsum((4 if j%2 else 2 if j<n else 1)*integrand(h*j)
                    for j in range(1,n+1))


def compare(name, geometry, data):
    A, mu, b, nu, residual = geometry
    _, _, Bp, Bm, _, _ = coefficients(geometry)
    sigma = (pi*M1*mu/2 + (3-pi*M1)/A)
    kappa = 5*(Bp+Bm)/21
    gamma = averaged(geometry)
    test = [direct(geometry,n) for n in (4096,16384)]
    print(name, "A, mu, b, nu, residual =", geometry)
    print(f"sigma={sigma:.13f} kappa={kappa:.13f} gamma={gamma:.13f}")
    print("Direct quadrature", test)
    assert abs(gamma-test[-1]) < 1e-11
    if name == "RN":
        assert abs(4*gamma - (17 + (22-4*pi**2/3)*M2 - 24*LOG)) < 1e-12
    # Extract the logarithmic coefficient by a decade difference, then
    # compare the individual finite parts with the predicted constant.
    rows = {float(r["tau"]): r for r in data if r["model"] == name}
    assert len(rows) == 14 and all(t in rows for t in (0.045, 0.05, 0.1))

    def residual(t):
        return (float(rows[t]["s_wave_slope"])-sigma)/t

    for u in (1e-4, 1e-5, 1e-6, 1e-7):
        t = float(f"{10*u:.0e}")
        slope = (residual(u)-residual(t))/log(10)
        value = residual(u)-kappa*log(1/u)
        error = float(rows[u]["refinement_delta"])/u
        print(f"  tau={u:g}   log estimate {slope:.7f}   finite part {value:.7f}"
              f"   refinement {error:.3g}")
    assert abs(value-gamma) < 8e-5
    assert abs(slope-kappa) < 1e-4
    assert error < 1e-5


if __name__ == "__main__":
    coarse, fine = arc(512), arc(1024)
    change = max(abs(x-y) for x,y in zip(coarse,fine))
    print("Arc refinement", change)
    assert change < 1e-11
    if "--stdin" in sys.argv:
        data = list(DictReader(sys.stdin))
    else:
        with Path(__file__).with_name("scattering.csv").open() as stream:
            data = list(DictReader(stream))
    compare("RN", (1, 2, 0, 1, 9), data)
    compare("limit-arc", fine, data)
