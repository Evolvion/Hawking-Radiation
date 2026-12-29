# Finite smooth comparisons at an outer radius

## Statement and replay

At fixed horizon area and $\tau$, let
$\Delta=\mathcal P_0(\mathrm{layer})-\mathcal P_0(\mathrm{RN})$
in the spherical normalization of the [hot certificate](hot-certificate.md).
The [independent executable](outer-certificate.cpp) checks these strict bounds.

| $\tau$ | $L$ | Lower bound on $10^9\Delta$ | Upper bound on $10^9\Delta$ |
|---:|---:|---:|---:|
| 0.05600 | 0.0020 | −4882 | −4874 |
| 0.05675 | 0.0001 | −16 | −8 |
| 0.05680 | 0.0001 | 14 | 22 |

The last two rows imply a zero of this finite comparison between the
two temperatures. They give no uniqueness assertion, no sign for a
functional derivative and no test of all possible competitors.

With C++17, signed 128-bit integers, FLINT 3 and `pkg-config`, run
from the `checks` directory with assertions enabled.

```sh
clang++ -O3 -std=c++17 -Wall -Wextra $(pkg-config --cflags flint) \
  outer-certificate.cpp -o /tmp/hawking-outer $(pkg-config --libs flint)
/tmp/hawking-outer
```

The independent inputs are the rational temperatures and heights above,
together with the fixed radius and width below. The program shares the
outward-rounded arithmetic and wave integration of the hot certificate.
It reads no tables. The three compact-band enclosures
are the open intervals $(-48819,-48741)$, $(-159,-81)$ and $(141,219)$
for $10^{10}\Delta_{\rm band}$ in the same row order.
The retained interval is $36(2/3)^{86}\le k\le36$.
The [Lean proof](../lean/HawkingRadiation/VerifiedOuter.lean) establishes
all three bounds independently. It combines
[existence and uniqueness of the metric](../lean/HawkingRadiation/FiniteLayerFixed.lean),
[admissibility and continuity](../lean/HawkingRadiation/FiniteLayerFamily.lean),
and the [tail allowance](../lean/HawkingRadiation/FiniteLayerBand.lean)
with the last two enclosures to prove a crossing for the fixed family.

## Geometry

Use the smooth cutoff $\chi$ of the hot certificate and prescribe
$$
 r=32/5+dx,\qquad d=1/20,\qquad \log A=-L\chi(x),\qquad S=E .
$$
Here $x$ runs from $-1$ to $1$, with $A=a=e^{-L}$ to the left and
$A=1$ to the right. This prescribes the lapse directly. The resulting
charge change is determined by the field equations.

Write $r_i=6.35$, $R=6.45$, $H=rf$ and $B=r^2Q$. On the core,
$\delta=\tau/a$, $q=1-\delta$, $H=(r-1)(1-q/r)$ and $B=q$.
Throughout $0.056\le\tau\le0.0568$, $0\le L\le0.002$,
$$
 0.94<q<0.95,\qquad 4.53<H_i=H(r_i)<4.57.
$$
On the layer, with primes denoting $x$ derivatives,
$$
 H'=d(1-B/r^2)-2H(\log A)',\qquad
 B'=(r^2-5rH-B)(\log A)'.
$$
While $0.7<B<0.95$, an integrating factor gives
$4.5<H_i e^{-2L}\le H\le H_i+2d<4.7$. Thus
$-113<r^2-5rH-B<0$, whence $0.7<q-113L\le B\le q<0.95$.
Continuation proves these estimates across the layer. The dominant
energy inequalities follow from $P\le0$, $S=E$ and
$E+P=H\,d(\log A)/dr\ge0$. The constant extensions of $A$ yield smooth
matching. The outer tail has
$$
 f=1-\mu/r+\nu/r^2,\qquad \nu=B(R),\qquad \mu=R+\nu/R-H(R).
$$
Hence $0<\nu<1$ and $1<\mu<2.1$, so $f>2/3$ on $r\ge R$.
At every parameter used in the executable the narrower bound $\mu<2$
is checked. For RN the core already joins the tail at $r_i$.

At fixed $L$ the metric depends continuously on $\tau$ by the usual
continuous dependence of solutions on compact intervals. At any fixed
$k>0$ the ingoing Frobenius solution varies continuously by uniform
convergence in a sufficiently small core neighborhood. On the outer
tail the outgoing reduced field solves the Jost integral equation.
Choose its optical origin at $R$. The Volterra series there converges
uniformly in $\tau$ since $w=k\tau/(4\pi)$ stays bounded away from
zero and the absolute integral of the potential
$\int_R^\infty |f_r|\,dr/r$ is uniformly bounded. More explicitly,
the kernel has modulus at most $1/w$, each iteration integrates an
ordered simplex and $|f_r|/r$ is bounded by an integrable multiple of
$r^{-3}$. The same convergence holds for the first optical derivative
using the cosine kernel in the outermost factor. Finite radial transfer
then gives continuity of the Wronskian. Unitarity gives both its
nonvanishing and a common integrable bound on the thermal density,
$60k/[\pi^2(0.056)^2(e^k-1)]$. Thus $\Delta$ is continuous, giving
the asserted zero for $L=10^{-4}$.

## Changes to the wave estimates

All unmodified recurrences and error estimates are given in the
[hot certificate](hot-certificate.md). We list the changes here.

**Layer.** Use the same regular variables and panel grid,
$$
 X=A^2H/d,\qquad Y=A(B-r^2-5rH),\qquad
 X'=-AY/r^2-5dX/r,\quad Y'=20d^2X/A-2dAr+5dY/r .
$$
The real bounds give $89<X<96$, $|Y|<195$. The code also checks
these bounds at each panel start for the modified lapse with constant
endpoint strips. On the panel disks $|\chi|<3$ and
$|A|,|1/A|<1.01$, $|r|<6.5$, $|1/r|<0.16$. Bootstrap
$|X|\le100$, $|Y|\le200$. The equations then give
$|X'|<10$, $|Y'|<14$. The distance in $x$ from the starting
point is at most $1/8$, so these bounds improve and $|X|>85$.
The geometry tail through degree 80 is at most $200/(3\cdot4^{80})$
per component. At real nodes $w<0.163$, and the wave matrix
$(wAr/X)J-(2d/r)D_2$ has norm below $0.04$ throughout the disk.
The previous local wave error $2^{-62}$ therefore suffices.

On the strips the changes of $A$ and $1/A$ are below $10^{-55}$.
The real geometry system has maximum-norm Lipschitz constant below
$0.1$, with forcing due to the modified coefficients below $10^{-54}$.
Over length two this costs less than $10^{-48}$ in each geometry
coordinate. Since $X>85$, the real wave matrix error is below
$10^{-46}$, and the same contraction argument bounds the wave error
by $10^{-40}$. These allowances are included by the shared layer solver.

**Core.** Use bands $[2b/3,b]$ with $b=36(2/3)^j$, $0\le j<86$,
and midpoint $c=5b/6$. On $|k-c|\le c/3$, $|\theta|=|k|/(4\pi)<10/3$.
For the Frobenius recurrence, $\delta\ge0.056$ implies
$|h_j|\le18^{j+1}$ from the rational generating function.
The matrix inverse bound $3/(2n)$ on the left of the recurrence is
unchanged. Since
$$
 \frac{(3/2)\,62}{1-18/120}<120,
$$
induction gives $\|V_n\|\le\sqrt2\,120^n$. Set $v=r-1$, $v_0=10^{-5}$.
At $v_0$ the norm is below two and the degree-six truncation error is
below $2(120v_0)^7<10^{-18}$.

Propagate the incoming column from $v_0$ to $r_i-1$ using
$r=r_0+hs$, $p(r)=v(v+\delta)$, $p(r)/p(r_0)=1+\alpha s+\beta s^2$,
$e=h/r_0$, $\Omega=hw r_0^2/(a p(r_0))$. The recurrence in the outward
branch of [Step](hot/nodes.hpp) takes coefficients of
$$
 (1+\alpha s+\beta s^2)
 \left(U_{1,s},U_{2,s}+\frac{2eU_2}{1+es}\right)
 =\Omega(1+es)^2(U_2,-U_1).
$$
The absolute disk bounds used for the inward row still hold.
The program verifies each step and initial norm, adds the degree-36
remainder $2^{-52}$ as an absolute error, and uses contraction for all
real outward steps. The core then passes through the layer, if present,
and meets the same inward tail solver.

**Analytic interpolation.** On each band $w_0=\tau c/(4\pi)<0.136$,
so $|\mu w|<3$, $|\nu w^2|<1$ on the disk. The outgoing expansion and
its [majorant checks](hot/bounds.hpp) apply unchanged. The optical
length of the core from the cutoff satisfies
$$
 \frac1a\int_{v_0}^{5.35}\left(1+\frac{1}{\delta v}
  -\frac{(1-\delta)^2}{\delta(v+\delta)}\right)dv
 \le \frac{5.35+\log(535000)/0.056}{0.99}<245 .
$$
The layer adds at most $2R/89<1$ since $dy/dx=Ar/X$.
The outer tail to $r_b=32/w_0$ adds at most $3r_b/2$. Consequently
$w_0\int dr/g<48+246w_0<82$, and $|\Im w|\le w_0/3$ gives
an exponent below 31. This proves the same complex surrogate
majorant. The 64-node interpolation error and the integration of the
reciprocal by degree-40 Taylor polynomials follow exactly as in the
hot certificate.

The omitted positive integrals now have combined bound
$$
 \frac{60}{\pi^2\tau^2}
 \left(36(2/3)^{86}+\frac{37}{e^{36}-1}\right)<10^{-10}.
$$
Each integral is enclosed separately with these tails before forming
the difference and testing the rational bounds in the table.
