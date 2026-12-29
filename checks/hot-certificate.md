# A spherical comparison at $\tau=9/10$

## Result and replay

Set $\mathcal P_0=P_0/(4P_{\rm BB})$ for the neutral, massless,
minimally coupled scalar on a fixed exterior. All three profiles below
have the same area and temperature. The computer-assisted enclosures are

| Profile | Lower bound on $\mathcal P_0$ | Upper bound on $\mathcal P_0$ |
|---|---:|---:|
| Reissner–Nordström (RN) | 1.792953093 | 1.792953098 |
| Sharp interface | 1.792951840 | 1.792951845 |
| Smooth layer | 1.792951833 | 1.792951838 |

The program also tests the differences directly. In units of $10^{-9}$
the sharp change relative to RN is between $-1256$ and $-1250$, and the
smooth change is between $-1262$ and $-1258$. Thus RN fails to minimize
the spherical contribution in the full smooth exterior class at this
temperature. The calculation does not address the angular sum.

On the compact interval $[32(2/3)^{66},32]$ the program first checks
that the weighted RN integral exceeds the sharp integral by more than
$10^{-6}$. This implies the numerical premise of
[`charged_comparison_of_band`](../lean/HawkingRadiation/HotTail.lean).
For the smooth layer, the same computation gives
$-12614<10^{10}\Delta_{\rm band}<-12586$.
The [Lean proof](../lean/HawkingRadiation/VerifiedHot.lean) independently
establishes this inequality for the [smooth exterior](../lean/HawkingRadiation/FiniteLayerFamily.lean)
and bounds the absolute tail error in the difference by $6\cdot10^{-10}$.
The two approaches give the same enclosure for the smooth spherical
power difference including both omitted tails. The sharp interface is
a separate comparison.

Use C++17 with signed 128-bit integers, FLINT 3 with Arb, and `pkg-config`.
From the `checks` directory run

```sh
clang++ -O3 -std=c++17 -Wall -Wextra $(pkg-config --cflags flint) \
  hot-certificate.cpp -o /tmp/hawking-hot $(pkg-config --libs flint)
/tmp/hawking-hot
```

The [verifier](hot-certificate.cpp) checks rational endpoints before
reporting success. It requires assertions. Its arithmetic uses
[256-bit Arb balls](hot/ball.hpp) and [dyadic intervals](hot/dyadic.hpp)
with integer endpoints in units of $2^{-54}$. Products of signed 64-bit
values fit into 128 bits. The two products of largest and smallest value
among the four endpoint products are rounded outwards. All conversions
to signed 64-bit integers are range checked. The verifier takes no input
from the floating-point tables. This is a separate computer-assisted
argument with the analytic error estimates below. It is independent of
the Lean kernel replay.

## Three exteriors

Work in horizon units and write $H=rf$, $B=r^2Q=-2r^2P$,
$g=Af$ and $d=1/20000$. On a core with constant lapse $a$, set
$\delta=\tau/a$, $q=1-\delta$, $H=(r-1)(1-q/r)$ and $B=q$.
The exterior tail has $A=1$ and $f=1-\mu/r+\nu/r^2$.
For its inner endpoint $R$ this gives
$\nu=B(R)$, $\mu=R+\nu/R-H(R)$.

For RN, $a=1$ throughout. For the sharp comparison, set $a=10/11$
and join the core to the tail at $R=1+2d$. If $H_0$ is the core value
there, use
$$
 H(R)=a^2 H_0,\qquad
 \nu=R^2+(q-R^2)a-5R H_0 a(1-a).
$$
These are the zero-width formulas for a lapse increase with $S=E$.
They follow by integrating $dH/d\log A=-2H$ and
$dB/d\log A=R^2-5RH-B$ through the interface. The wave column is
continuous there. The sharp calculation is a separate comparison. The
smooth witness is checked in its own right.

For the smooth layer let $r=1+2d+dx$ on $-1\le x\le1$ and put
$$
 \chi(x)=(1+\exp(2x/(1-x^2)))^{-1},\qquad A=\exp(-\chi/10).
$$
Extend $\chi$ by one on the left and zero on the right, with the
endpoint values defined by continuity. The extension is smooth.
The core has $a=\exp(-1/10)$ and the tail starts at $R=1+3d$.
The radial equations with $S=E$ become
$$
 H'=d(1-B/r^2)-2H(\log A)',\qquad
 B'=(r^2-5rH-B)(\log A)'.
$$
Here primes denote $x$ derivatives. Initially $0.005<q<0.006$,
$H_0=d(1-q/(1+d))$. As long as $0<B<0.11$, integration gives
$4\cdot10^{-5}<H_0e^{-1/5}\le H\le H_0+2d<0.00015$.
Consequently $B'\ge0$ and $B\le q+R^2/10<0.11$, closing the bounds
by continuation. The dominant energy inequalities follow from
$P\le0$, $S=E$ and $E+P=H\,d(\log A)/dr\ge0$. At the joins, constant
extensions of the lapse give the exact core and tail with smooth matching.
The tail has $H>0$ and $H_r=1-\nu/r^2>0$. These exteriors have a
regular nondegenerate horizon, unit asymptotic lapse and finite mass.
In the smooth example the charge variable $B$ **increases** through
the layer.

## Frequency-by-frequency comparison

Write $t=\tau/(4\pi)$, $w=tk$, $y=r_*$ and $dy/dr=1/g$. For the
incoming core solution and the outgoing solution use
$$
 U=(\phi,\phi_y/w),\qquad C=(-r^2\psi_y,wr^2\psi),\qquad
 W=C\cdot U,\qquad D=1/|W|^2 .
$$
The normalizations are $\phi\sim e^{-iwy}$ at the horizon and
$r\psi\sim e^{iwy}$ at infinity. With
$J(X,Y)=(Y,-X)$ and $D_2(X,Y)=(0,Y)$, the equations are
$$
 U_r=(w/g)JU-(2/r)D_2U,\qquad C_r=(w/g)JC+(2/r)D_2C .
$$
The dot product is bilinear. It is constant by these equations. At real
$w$, forward propagation of $U$ and backward propagation of $C$ are
contractions for the Euclidean norm. At complex $w$ their norm growth is
at most $\exp(|\Im w|\int dr/g)$ along the respective paths.

At real $w$ the end normalizations and the differential equations give
$\Im(\overline{U_1}U_2)=-1/r^2$ and
$\Im(\overline{C_1}C_2)=w^2r^2$. Both identities persist across the
sharp interface by continuity at the join. Hence
$|C\cdot U|^2-|C\cdot\overline U|^2=4w^2$, which proves the flux
bound $0<4w^2 D\le1$ also for that comparison.

The [node calculation](hot/nodes.hpp) evaluates a truncated surrogate for
$W$ with the two end phases removed. Only its modulus matters at real
frequencies. Divide the interval up to $32$ into 66 contiguous bands
$[2b/3,b]$, $b=32(2/3)^j$, $j=0,\ldots,65$. On each, let $c=5b/6$
be its midpoint, $w_0=tc$ and $r_b=32/w_0$. Keep this radius fixed in
the entire disk $|k-c|\le c/3$.

### Core expansion

Set $v=r-1$, $\theta=w/\tau$ and remove the incoming phase by writing
$U=v^{-i\theta}V$. With $V_0=(1,-i)$, the Taylor coefficients of $V$
satisfy
$$
 (nI-\theta(J+iI))V_n=\sum_{j=0}^{n-1}
  \left[\theta h_j J-2(-1)^jD_2\right]V_{n-1-j},
 \qquad
 \sum_{j\ge0} h_j v^j=\frac{2\delta-1+\delta v}{v+\delta}.
$$
The two eigenvalue moduli of the matrix on the left are $n$ and
$|n-2i\theta|$. On the disk the latter is at least $2n/3$ by
comparison with its value at the real center. The matrix is normal.
Since $|\theta|<3$ and $|h_j|\le2^j$, induction gives
$\|V_n\|\le\sqrt2\,10^n$. Indeed the geometric sum in the induction
is bounded by $5(3/2)/(1-2/10)<10$. At $v\le3/20000$ the sum
through order six has norm below two and error below $10^{-18}$.

### Outgoing expansion

Write $z=wr$, $a_1=\mu w$, $a_2=\nu w^2$ and
$m=r\psi e^{-iwy}$. On the outer charged tail its equation is
$$
 f m_{zz}+(f_z+2i)m_z-f_z m/z=0,\qquad
 f=1-a_1/z+a_2/z^2.
$$
Insert $m_N=\sum_{j=0}^N b_j z^{-j}$ with $N=28$, $b_0=1$, $b_1=0$,
$$
 2ij b_j=j(j-1)b_{j-1}-a_1(j-1)^2 b_{j-2}
            +a_2(j-1)(j-2)b_{j-3}.
$$
Out-of-range coefficients are zero. The phase-removed row is
$(f(m_N-zm_{N,z})-iz m_N,z m_N)$ at $r_b$.

On the frequency disk $|a_1|<3$, $|a_2|<1$ and
$64/3\le|z_b|\le128/3$. The code takes the absolute-value recurrence
using 3 and 1 as majorants. It checks $|m_N|<2$, $|z_b m_{N,z}|<1$
and row norm below 175. For the real band $z_b\ge128/5$.
Let $R_j$ be the right-hand majorant in the recurrence for
$j=N+1,N+2,N+3$. The residual of the differential equation has
absolute integral at most
$$
 \eta=\sum_{j=N+1}^{N+3}\frac{R_j}{j(128/5)^j}.
$$
Indeed the remaining powers are $z^{-j-1}$. In the reduced equation for
$Y=e^{iwy}m$, using $wy$ as independent variable, the residual acquires
a factor $f e^{iwy}$ and the integration element is $dz/f$.
The free first-order system on $(Y,Y_{wy})$ is a rotation.
Its perturbing potential has absolute integral bounded by
$$
 \int_{z_b}^\infty |f_z|\,dz/z
 \le 3/[2(128/5)^2]+2/[3(128/5)^3]<\log2.
$$
Variation of constants from infinity therefore bounds the pair error
by $2\eta$. The row transformation has norm at most $1+2z_b$.
Contraction and the core bound give a total real-frequency error
in $W$ below $10^{-12}$, including the core truncation.

### The smooth layer

The [geometry calculation](hot/layer.hpp) uses
$X=A^2H/d$, $Y=A(B-r^2-5rH)$. Differentiation cancels the lapse derivative,
$$
 X'=-AY/r^2-5dX/r,\qquad Y'=20d^2X/A-2dAr+5dY/r .
$$
For real $x$ the preceding bounds give $0.65<X<3.1$ and $|Y|<1.01$.
The wave equation becomes
$$
 U'=(wAr/X)JU-(2d/r)D_2U .
$$

Replace $A$ by its limiting constant on the two strips
$127/128\le|x|\le1$. Both $A$ and $1/A$ change by less than
$10^{-55}$ since $|2x/(1-x^2)|\ge127$ there. The geometry system
has real maximum-norm Lipschitz constant below two, and changing the
coefficients along the exact solution contributes less than $2\cdot
10^{-54}$ per unit $x$. Grönwall's inequality on length two gives
errors below $10^{-48}$ in both coordinates, added to the endpoint
balls when computing the exterior parameters. The wave matrix changes by
less than $10^{-46}$ at real frequencies in the integration range.
Contraction bounds the resulting wave error by $10^{-40}$.

The strip intervals are single panels. Divide each distance range
$[2^{-j},2^{1-j}]$ from either endpoint into eight equal panels for
$j=3,\ldots,7$. The remaining interval $[-3/4,3/4]$ has 48 equal
panels. On each of the 130 intervals write $x=x_0+hs$ with
$0\le s\le1$. Its analytic coefficient formulas continue to $|s|\le4$
using the relevant one-sided expression at a strip boundary.
In particular $4h\le1/8$. Away from the constant strips these disks
avoid the singularities $x=\pm1$.

For $u=1/(1-x)-1/(1+x)$, if $|x_0|\le2/5$, then
$|\Im u|\le(1/4)/(1-2/5-1/8)^2<\pi/2$. Otherwise
$|\Re u|\ge 1/(1-2/5+1/8)-1/(1+2/5-1/8)>1/2$.
The latter estimate uses the real extrema of the reciprocal of a disk
centered on the positive real axis. Thus $|\chi|<3$ and
$|A|,|1/A|<1.35$ in all these disks.

Starting with the checked panel values, bootstrap $|X|\le4$,
$|Y|\le1.1$ on a disk. Since $|r|,|1/r|\le1.001$, the equations give
$|X'|<1.5$ and $|Y'|<0.0005$. Integration from the panel center over
length at most $1/8$ improves both bounds and gives $|X|>0.46$.
With $0<w<2.3$, the wave matrix norm per unit $x$ is then below
seven. A wave column of initial norm below four stays below
$4e^{7/8}<12$ throughout the disk.

Evaluate the two geometry series through degree 80 using ball arithmetic.
Their endpoint errors are bounded by $4/(3\cdot4^{80})$ from Cauchy's
estimate. The wave Taylor series of degree 32 has local remainder at
most $12/(3\cdot4^{32})=2^{-62}$. The wave starts each step at the
center of the preceding intervals. Roundoff, endpoint strip errors and
Taylor tails are added to the error budget without growth at real $w$.

### Inward propagation on the tail

For $r\ge R$ use $p(r)=r^2-\mu r+\nu$. At each step set
$r=r_0-hs$, $e=h/r_0$, $\Omega=hw/f(r_0)$,
$p(r)/p(r_0)=1-\alpha s+\beta s^2$. The recurrence in the verifier
is obtained by taking coefficients of
$$
 (1-\alpha s+\beta s^2)\left(C_{1,s},
 C_{2,s}+\frac{2eC_2}{1-es}\right)
 =\Omega(1-es)^2(-C_2,C_1).
$$
The program checks $4e<1$, $4\alpha+16\beta<1$ and
$$
 \frac{\Omega(1+4e)^2}{1-4\alpha-16\beta}+\frac{2e}{1-4e}<\frac94.
$$
This bounds the matrix norm on $|s|\le4$. The initial row norm at each
step is checked to be below 256. The degree-36 local truncation error
is at most $256e^{9}/(3\cdot4^{36})<2^{-52}$. As in the layer,
contraction controls the accumulated real-frequency error. At the join
the row uncertainty is multiplied by two, the bound for the propagated
core norm. The incoming uncertainty is multiplied by the norm bound of
the computed row center.

## Certified frequency integration

### Interpolating the complex Wronskian

The exact real metric with both end series truncated supplies the
analytic surrogate for interpolation. In particular the scattering
boundary is placed at the same $r_b$ throughout a band. The core
series has no poles in the frequency disk. The outer data are analytic
there since $k\ne0$, and propagation on finite intervals is analytic
in $w$ by the convergent Picard series.

For all three profiles, the verifier checks $p(R)>4\cdot10^{-5}$,
$2R-\mu>0.89$, $1<\mu<1.11$ and $0<\nu<0.11$.
Expanding $p(r)$ in $r-R$ gives
$p(r)\ge0.88r(r-R+1/40000)$, so
$1/f\le1+2/(r-R+1/40000)$. The optical length to $r_b$ satisfies
$$
 w_0\int_R^{r_b}\frac{dr}{f}
 \le32+2w_0\log(40000r_b)
 \le32+4\log(640000)<86,
$$
using $w_0\le2$. The additional optical length through the smooth layer
is below three by the positive lower bounds for $H$ and $A$.
Consequently the surrogate Wronskian on $|k-c|\le c/3$ has magnitude
at most $M=2\cdot175\exp(31)$, using $|\Im w|\le w_0/3$.

Use 64 Chebyshev roots in $\xi=5(k-c)/c$. On $|\xi|=5/3$,
$|T_{64}(\xi)|\ge(3^{64}-3^{-64})/2$, by writing
$\xi=(\zeta+\zeta^{-1})/2$ with $|\zeta|\ge3$. The Cauchy interpolation
remainder is bounded on $[-1,1]$ by
$5M/(3^{64}-3^{-64})<10^{-12}$. Indeed the contour length divided
by $2\pi$ and by its distance from this segment is $5/2$.
The cardinal polynomials have sum of squares at most two on
$[-1,1]$ by discrete cosine orthogonality. Their absolute sum is
therefore at most $\sqrt{128}<12$.

Let $P$ interpolate the computed complex centers, and $E$ be the
largest node error from arithmetic and propagation. We have
$$
 \big||W|-|P|\big|\le\varepsilon=12E+2\cdot10^{-12}.
$$
The exact phase convention is immaterial in this estimate.

### Integrating the reciprocal

The [thermal integral](hot/integrate.hpp) uses
$Q=(\Re P)^2+(\Im P)^2$ as a real polynomial. Its complex continuation
uses the same coefficients. Bisect the interval in $\xi$ until,
after rescaling each subinterval to $-1\le v\le1$, we have
$$
 m=q_0-\sum_{j\ge1}2^j |q_j|>q_0/2>0,\qquad
 Q=\sum q_j v^j.
$$
Also check $\sqrt m>\varepsilon$. On the real subinterval,
$$
 \left|D-\frac1Q\right|
 \le\frac{2\varepsilon}{(\sqrt m-\varepsilon)^3}.
$$
Write $k=z+av$ with $a>0$, $z>2a$.
The Planck density $p_T(k)=15k^3/(\pi^4(e^k-1))$ on $|v|\le j$
is bounded in modulus by
$M_j=15(z+ja)^3/(\pi^4(\exp(z-ja)-1))$ for $j=1,2$.
Integrate the degree-40 Taylor polynomial in $v$ of $p_T(k)/Q$
term by term. The reciprocal is analytic on $|v|\le2$ because $|Q|\ge m$
there. Add the two absolute error bounds
$$
 2a\frac{M_2}{m\,2^{40}}
 \quad\text{and}\quad
 2aM_1\frac{2\varepsilon}{(\sqrt m-\varepsilon)^3}.
$$
The first follows from Cauchy's estimate, the second from replacing
$1/Q$ by $D$ on the real axis.

Finally, $0\le\Gamma_0\le1$ gives $0\le D\le1/(4t^2k^2)$.
The omitted parts below $k_{\min}=32(2/3)^{66}$ and above 32 are
nonnegative with combined integral at most
$$
 \frac{60}{\pi^2\tau^2}
 \left(k_{\min}+\frac{33}{e^{32}-1}\right)<10^{-9}.
$$
The code adds the interval from zero to this upper bound before
checking the stated inequalities.
