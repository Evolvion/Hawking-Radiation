# The endpoint lapse variation

At $\tau=1$ the charged exterior is Schwarzschild. Fix the test radius
$R=10001/10000$ in horizon units. The [verifier](endpoint-certificate.cpp)
encloses the response per unit integrated lapse increase,
$$
 -27626 < 10^9 K_c(1,R) < -27610 .
$$
Here $K_c$ acts on $c=A'$. The lapse and its logarithm have identical
first variations at $A=1$. The sign concerns the **spherical** power
$\mathcal P_0=P_0/(4P_{\rm BB})$.

The direction is formal at $\tau=1$. By continuity there exists
$\tau_0<1$ such that $K_c(\tau,R)<0$ for $\tau_0<\tau<1$.
At each such temperature the local variation theorem gives smooth
perturbations of arbitrarily small positive size with lower spherical
power. Thus there is no final temperature interval ending at one on
which Reissner–Nordström minimizes the spherical power. The size of
this neighborhood and the total angular power remain open.

## Replay

From the `checks` directory, with FLINT 3 including Arb and a C++17
compiler supporting signed 128-bit integers, run

```sh
clang++ -O3 -std=c++17 -Wall -Wextra $(pkg-config --cflags flint) \
  endpoint-certificate.cpp -o /tmp/hawking-endpoint $(pkg-config --libs flint)
/tmp/hawking-endpoint
```

The program requires assertions and reads no numerical input. It uses
the [same 256-bit real balls](hot/ball.hpp) and
[integer intervals](hot/dyadic.hpp) as the
[finite-temperature comparison](hot-certificate.md). Four endpoint
products and outward rounding give each dyadic product in units of
$2^{-54}$. Products of signed 64-bit integers fit the signed 128-bit
temporaries, including the rounding adjustment. The program checks
narrowing and rounds Arb endpoints outwards. The integral bounds below
are computer-assisted estimates external to the Lean kernel.

| Contribution | Verified bound |
|---|---:|
| Retained frequencies | $-27624<10^9 K_{\rm middle}<-27612$ |
| Low frequencies | $\lvert K_{\rm low}\rvert <10^{-28}$ |
| High frequencies | $\lvert K_{\rm high}\rvert <10^{-10}$ |

For the [endpoint exclusion](../lean/HawkingRadiation/VerifiedEndpoint.lean),
Lean independently proves $K_{\rm middle}\le-27/10^6$ on
$[42(2/3)^{200},42]$. Its [omitted-frequency bound](../lean/HawkingRadiation/TransitionConclusion.lean)
of $2\cdot10^{-6}$ in absolute value suffices for strict negativity.
The tighter bounds in the table give the interval printed in the paper.

## Which linear functional is evaluated?

Put $d=1/10000$, $R=1+d$, $t=1/(4\pi)$, $w=tk$ and $f=1-1/r$.
A dot in this note denotes the formal variation for one unit of
integrated $c$ at $R$. The speed response $h_c$ and inverse-speed
response $v_c=-h_c/f^2$ are
$$
 h_c(r,R)=
 \begin{cases}
 -f^2,& 1<r<R,\\
 d(2r-3-4d)/r^2,&r\ge R,
 \end{cases}
 \qquad
 v_c(r)=
 \begin{cases}
 1,&1<r<R,\\
 d\left[\dfrac{1+4d}{(r-1)^2}-\dfrac{2}{r-1}\right],&r\ge R .
 \end{cases}
$$
This is the substitution $\tau=1$, $s=R$ in the lapse kernel,
including the change of the core required to keep $\tau$ fixed.
The single value at $R$ does not affect the integral.

Use $dy/dr=1/f$ for the physical tortoise variable. The incoming
column and outgoing row are
$$
 Y=(\phi,\phi_y/w),\qquad C=(-r^2\psi_y,wr^2\psi).
$$
They have $\phi\sim e^{-iwy}$ at the horizon and $r\psi\sim e^{iwy}$
at infinity, up to unit phases. Write $J(u,v)=(v,-u)$,
$D_2(u,v)=(0,v)$ and represent rows by their two entries. Then
$$
 Y_r=(wJ/f-2D_2/r)Y,\qquad C_r=(wJ/f+2D_2/r)C .
$$
The bilinear product $W=C\cdot Y$ is constant. Flux gives
$|W|^2-|C\cdot\overline Y|^2=4w^2$. The normalized spherical
transmission is $D=\Gamma_0/(4w^2)=1/|W|^2$.

With $p(k)=15k^3/(\pi^4(e^k-1))$, the endpoint kernel is
$$
 K_c(1,R)=\int_0^\infty p(k)F(k)\,dk,\qquad
 F(k)=-2wD\int_1^\infty
       v_c(r)\Re\frac{C\cdot JY}{W}\,dr .
$$
The final section establishes absolute convergence. The sign follows
from the matching identity below.

For an explicit check against the Lean definitions, let $x=tr$ and
form the two thermal solutions $P=(\psi/t,\psi_y/(tw))$ and $Y$.
Write $L_Z=x(Z_1+iZ_2)/2$ and $B_Z=x(Z_1-iZ_2)/2$. The corresponding
mixed amplitude and correction are
$$
 M=B_P L_Y-L_P B_Y,\qquad b=\frac{L_P B_Y}{M}.
$$
Direct substitution gives $W=-2ikM$ and
$(C\cdot JY)/W=-i(1+2b)$, since $J$ multiplies $L_Y$ by $-i$
and $B_Y$ by $i$. Therefore
$$
 -2wD\Re\frac{C\cdot JY}{W}=t\,4kD\Re(ib).
$$
This is $t$ times the response in
[TransitionDerivative.lean](../lean/HawkingRadiation/TransitionDerivative.lean).
The factor $t$ converts $dx$ to $t\,dr$, as in
[TransitionPower.lean](../lean/HawkingRadiation/TransitionPower.lean).
Integrating against $v_c$ and $p$ yields precisely the lapse price in
[TransitionKernels.lean](../lean/HawkingRadiation/TransitionKernels.lean).

### Reduction to a single matching product

The incoming tangent $U$ on $1<r\le R$ solves
$$
 U_r=(wJ/f-2D_2/r)U+w v_c JY,\qquad U\to0\quad(r\downarrow1).
$$
For each frequency band choose a finite $r_b>R$ as specified below.
On $R\le r\le r_b$ the outgoing tangent $T$ solves
$$
 T_r=(wJ/f+2D_2/r)T+w v_c JC .
$$
Beyond $r_b$ remove the variation of the free outgoing phase. This
changes the source to $w v_c(J-iI)C$, with $T$ continuous at $r_b$.
The construction at infinity below gives $T=o(r)$ there. The reduced
incoming wave and its normalized derivative stay bounded at infinity
by the integrable reduced potential, so $Y=O(1/r)$ at fixed $w>0$.
Near the horizon $C$ is bounded by contraction.

Differentiating $C\cdot U$ gives $w v_c\,C\cdot JY$.
Differentiating $T\cdot Y$ gives its negative, with the extra term
$-iw v_c W$ above $r_b$. This extra term vanishes after division
by $W$ and taking real parts. Integration on both sides of $R$
now gives the formula used in the code,
$$
 Z=(T\cdot Y+C\cdot U)(R),\qquad
 F(k)=-2\frac{\Re(\overline W Z)}{|W|^4}.
$$
The identity uses the two inhomogeneous linear equations directly.
It requires no exchange of an infinite-frequency integral with a
parameter derivative.

## Truncation at the two ends

The [node solver](endpoint/nodes.hpp) evaluates an analytic surrogate
for $W,Z$. It uses finite series at the two ends and the exact
finite-segment transfer in between. The radial Taylor errors are
charged separately at the real nodes.

There are 200 geometric bands $[2b/3,b]$, with $b=42(2/3)^j$ for
$j=0,\ldots,199$. Write $k=k_0(1+\xi/5)$ with $k_0=5b/6$,
$w_0=tk_0$ and $r_b=38/w_0$. On $|\xi|\le 5/3$ we have
$w_0<2.8$, $|w|\le 4w_0/3<4$ and $|\Im w|\le w_0/3$.
For $z=wr$ the matching point satisfies
$2\cdot38/3\le |z_b|\le4\cdot38/3$ on the disk, and
$z_*=4\cdot38/5\le z_b\le z^*=6\cdot38/5$ on the real band.

### Incoming data

At $\rho=r-1$ write $Y=\rho^{-iw}V$ and $U=\rho^{-iw}\dot V$,
with $V_0=(1,-i)$ and $\dot V_0=0$. Since $1/f=1/\rho+1$ and
$v_c=1$ in the core, the power series satisfy
$$
 \begin{aligned}
 A_n&=nI-w(J+iI),\\
 A_n V_n &= w J V_{n-1}-2D_2\sum_{j=0}^{n-1}(-1)^j V_{n-1-j},\\
 A_n\dot V_n &= wJ(\dot V_{n-1}+V_{n-1})
       -2D_2\sum_{j=0}^{n-1}(-1)^j\dot V_{n-1-j}.
 \end{aligned}
$$
The matrix $A_n$ is normal with eigenvalues $n,n-2iw$.
On the frequency disk,
$|n-2iw|\ge |n-2iw_0|-2w_0/3\ge 2n/3$.
Induction gives $\|V_n\|+\|\dot V_n\|\le\sqrt2\,20^n$,
since the recurrence factor is bounded by
$(3/2)(2\cdot4+2)/(1-1/20)<20$.
At $\rho=d$ both the infinite and finite sums have combined norm
below two. Truncation after degree eight costs at most $2(20d)^9$.
Removing the common phase $d^{-iw}$ from $W,Z$ leaves $F$ unchanged
at real $w$. In the interpolation estimates $W,Z$ use this same
phase convention.

### Outgoing data and tangent

Choose the free phase with $y(r_b)=0$. Write
$$
 f=1-a/z+c_2/z^2,\qquad
 a=w,\quad c_2=0,\qquad
 \dot a=-2dw,\quad \dot c_2=-(3+4d)dw^2 .
$$
Thus $\dot f=h_c$ on the tail, and $\dot{(1/f)}=v_c$.
Set $m=r\psi e^{-iwy}$, $u=fm_z$ and $\mathcal V=f_z/z$. The reduced
equations and their formal tangents are
$$
 \begin{aligned}
 m_z&=u/f,&
 u_z&=-2iu/f+\mathcal V m,\\
 \dot m_z&=\dot u/f+v_c u,&
 \dot u_z&=-2i\dot u/f-2iv_c u+\mathcal V\dot m+\dot{\mathcal V} m .
 \end{aligned}
$$
At infinity $(m,u)\to(1,0)$ and $(\dot m,\dot u)\to(0,0)$.
The row and the tangent with its phase variation removed are
$$
 \begin{aligned}
 C&=e^{iwy}\big((f-iz)m-zu,zm\big),\\
 T&=e^{iwy}\big((f-iz)\dot m+\dot f m-z\dot u,z\dot m\big).
 \end{aligned}
$$
Substitution gives the stated outer equation with source
$w v_c(J-iI)C$.

The free system for $(m,u)$ omits $\mathcal V$. Between any two real
$z$ on the tail its transition matrix is upper triangular.
It has diagonal entries $1,\lambda$ and upper entry
$(1-\lambda)/(2i)$ with $|\lambda|=1$. Hence a forcing $(a_0,b_0)$
contributes at most $\int(|a_0|+|b_0|)\,dz$ to the maximum norm
before accounting for $\mathcal V$. The potential is integrable and the
backward Volterra series converges by the usual factorial estimate
for iterated ordered integrals. In particular $m$ stays bounded
and $u=O(z^{-2})$ by its equation. The tangent forcing is integrable
because $v_c=O(z^{-1})$ and $\dot{\mathcal V}=O(z^{-3})$. This constructs
the tangent with the designated limit and proves $T=o(r)$.

For the surrogate let $m_N=\sum_{j=0}^{N}b_j z^{-j}$ with $N=32$,
$b_0=1$, $b_1=0$. Set $u_N=fm_{N,z}$, so that
$\dot u_N=\dot f m_{N,z}+f\dot m_{N,z}$. Matching powers gives
$$
 2ij b_j=j(j-1)b_{j-1}-a(j-1)^2b_{j-2}
            +c_2(j-1)(j-2)b_{j-3}.
$$
The code differentiates this recurrence at fixed $z$. On the disk,
$|a|+|\dot a|<4$ and $|c_2|+|\dot c_2|<1$. To bound
$|b_j|+|\dot b_j|$, replace the minus by a plus and $a,c_2$ by
$4,1$ on the right, dividing by $2j$. Call the majorants $B_j$,
zero outside $[0,N]$, and the right-hand sides $R_j$.
For
$$
 M_0=\sum B_j(3/76)^j,\qquad M_1=\sum jB_j(3/76)^j ,
$$
the code checks
$(2+2\cdot 152/3)M_0+2M_1<220$.
This bounds the combined row norm at the join because
$0<f(r_b)<1$ and $|\dot f(r_b)|<1$.

The residual of the finite series in
$(fm_z)_z+2im_z-\mathcal V m=0$ has only the powers $z^{-j-1}$ for
$j=N+1,N+2,N+3$. The sum of the absolute integrals from $z$ to infinity for
this residual and its tangent is bounded by
$$
 \eta(z)=\sum_{j=N+1}^{N+3}\frac{R_j}{jz^j}.
$$
For real $z\ge z_b$, the code checks the constants giving
$$
 \exp\left(\int_{z_b}^\infty |\mathcal V|\,dz\right)
 \le \exp\left(\frac{w}{2z_*^2}\right)<2,\qquad
 |v_c|\le 1/z,\qquad |\dot{\mathcal V}|\le 1/z^3 .
$$
The triangular estimate and Grönwall give a maximum-norm error
$2\eta(z)$ for $(m,u)$. The tangent error has the additional
forcing bounded by $(3|v_c|+|\dot{\mathcal V}|)\,2\eta(z)$.
Using $\eta(v)\le\eta(z)(z/v)^{N+1}$ for $v\ge z$,
the maximum-norm error in $(\dot m,\dot u)$ is at most
$$
 2\eta(z)\left(1+\frac{6}{N+1}+\frac{1}{z^2}\right)<3\eta(z).
$$
Consequently the combined row error at $r_b$ is at most
$6(1+3z^*)\eta(z_*)$. This uses the residual of a finite
Laurent polynomial and does not assume convergence of the series
as its degree grows.

## Finite transfer and interpolation

At complex $w$ the inward transfer on $C$ has norm at most
$\exp(|\Im w|\int dr/f)$, by the Hermitian part of its generator.
For the pair $(C,T)$ with sum norm, variation of constants adds
the factor $1+|w|\int |v_c|\,dr$. The two bounds on the full
transfer interval follow from
$$
 \begin{aligned}
 w_0\int_R^{r_b}\frac{dr}{f}
 &\le 38+w_0\log\frac{38}{w_0d}<72,\\
 |w|\int_R^{r_b}|v_c|\,dr
 &\le \frac{4w_0}{3}
       \left(1+4d+2d\log\frac{38}{w_0d}\right)<4 .
 \end{aligned}
$$
Indeed $w_0\log(38/(w_0d))$ is increasing up to $w_0=2.8$
and $\log(38/(2.8d))<12$. At real frequencies the first growth
factor equals one. Hence the end expansions together cost at most
$$
 5\left[2\cdot 6(1+3z^*)\eta(z_*)+220\cdot 2(20d)^9\right]
 <10^{-12}
$$
in either matching product, using the exact core norm bound and
the finite row bound. These errors apply uniformly on the real band.

Both surrogates are analytic in the frequency disk. The core
matrices are invertible and the outer Laurent polynomials have
$z_b\ne0$ throughout the disk. The transfer on a fixed finite
interval is analytic by the Picard series. Both products have modulus
at most $M=2\cdot220\cdot5 e^{24}$.
The exact surrogate at 64 Chebyshev roots has interpolation error
$$
 \frac{5M}{3^{64}-3^{-64}}<10^{-12}.
$$
On $|\xi|=5/3$, writing $\xi=(\zeta+\zeta^{-1})/2$ with $|\zeta|\ge1$
gives $|\zeta|\ge3$. Thus $|T_{64}(\xi)|\ge(3^{64}-3^{-64})/2$.
The contour length divided by $2\pi$ and by its distance to the real
segment is $5/2$, giving the stated Cauchy interpolation bound.
Discrete cosine orthogonality bounds the sum of squares of the cardinal
polynomials by two on $[-1,1]$. Their absolute sum is below 12.

### Validating the real nodes

For an inward step $r=r_0-hs$, put $e=h/r_0$,
$\Omega=hw/f(r_0)$ and $\Pi(r)=r^2 f$. Write
$$
 \frac{\Pi(r)}{\Pi(r_0)}=1-\alpha s+\beta s^2,\qquad
 -\frac{\dot\Pi(r)}{\Pi(r_0)}=u_0+u_1s,\qquad
 \dot\Pi(r)=d(2r-3-4d).
$$
For a two-component function $X$, let
$\mathcal L X=(X_{1,s}, X_{2,s}+2eX_2/(1-es))$.
With $q=1-\alpha s+\beta s^2$, the two recurrences come from
$$
 \begin{aligned}
 q\mathcal L C&=-\Omega (1-es)^2 JC,\\
 q\mathcal L T&=-\Omega (1-es)^2 JT+(u_0+u_1s)\mathcal L C .
 \end{aligned}
$$
In the second line the derivative of the unscaled polynomial
$\Pi(r)$ supplies the source. It already accounts for the variation
of the normalization at $r_0$.

At each step the code checks $4e<1$, $m_0=1-4\alpha-16\beta>0$ and,
with $L=\Omega(1+4e)^2/m_0$,
$$
 L+\frac{2e}{1-4e}<\frac94,\qquad
 L\frac{|u_0|+4u_1}{m_0}<16.
$$
These bound the diagonal and forcing matrices on $|s|\le4$.
Each recentered initial vector has norm below 256. Integrating on
rays gives bounds $256e^9$ and $256(1+4\cdot16)e^9$ there.
The degree-42 endpoint errors are therefore bounded by
$256\cdot66 e^9/(3\cdot4^{42})<2^{-54}$.

After each step the integer intervals are recentered. The sum of
the four endpoint distances bounds the Euclidean vector error.
Let $E_C,E_T$ be the accumulated rounding and Taylor errors in
the two vectors, before propagating their effects. Real diagonal
transfer is contractive, and the off-diagonal transfer from any
intermediate point is bounded by four. Thus the final vector errors
are bounded by $E_C$ and $E_T+4E_C$. With core norm below two,
the resulting node errors are bounded by $2E_C$ and
$2(E_T+5E_C)$ plus the radii of the final ball arithmetic.

## Integration on a frequency band

The [thermal calculation](endpoint/integrate.hpp) interpolates the
complex node centers for $W$ and $Z$ by polynomials $P,G$. Use errors
$\epsilon,\delta$ respectively, each equal to twelve times the maximum
corresponding nodal error plus $2\cdot10^{-12}$ for interpolation and
the two ends. On the real line form
$$
 Q=|P|^2,\qquad A=-2\Re(\overline P G),\qquad S=|G|^2 .
$$
Each extends as a polynomial with the same real coefficients. Subdivide
and rescale each thermal panel to $k=b+av$, $-1\le v\le1$ with $a>0$.
Let $q_j,A_j,S_j$ be the rescaled coefficients. Check
$$
 m_Q=q_0-\sum_{j\ge1}2^j|q_j|>q_0/2>0,\quad
 m=\sqrt{m_Q}-\epsilon>0,\quad b>2a .
$$
Thus $|Q|\ge m_Q$ on the disk $|v|\le2$. For the real segment and
$G_0=\sqrt{\sum|S_j|}$,
$$
 \left|F-\frac{A}{Q^2}\right|
 \le \frac{2\delta}{m^3}+\frac{6\epsilon G_0}{m^4}.
$$
Indeed, replacing $Z$ by $G$ gives the first term. Viewed as a map
of real two-vectors, $W\mapsto W/|W|^4$ has derivative norm
$3/|W|^4$. On the straight segment from $P$ to $W$ the norm stays
above $m$, giving the second term.

Set $M_j=15(b+ja)^3/[\pi^4(e^{b-ja}-1)]$ for $j=1,2$.
These bound the Planck weight on $|v|\le j$.
Integrate the degree-44 Taylor polynomial of $p(k)A/Q^2$
term by term. The reciprocal is analytic on $|v|\le2$.
The total allowance from Cauchy's estimate and the replacement on
the real segment is
$$
 2a M_2 \frac{\sum_j 2^j |A_j|}{m_Q^2\,2^{44}}
 +2a M_1\left(\frac{2\delta}{m^3}
             +\frac{6\epsilon G_0}{m^4}\right).
$$
The 200 bands, subdivided into 1,529 integration panels, cover
$[\kappa,42]$ with $\kappa=42(2/3)^{200}$.
The verifier checks $K_{\rm middle}<-27/10^6$ independently
of its estimates of the omitted intervals.

## Omitted frequencies

Write $z=wr=kx$. The bound for the response per unit optical
perturbation in horizon coordinates is
$$
 4wD\,|\Re(ib)|\le
 \begin{cases}
 50/w^2,&z\le1,\\
 5050/(w\sqrt z),&z\ge1 .
 \end{cases}
$$
Here $b=L_P B_Y/M$ is the correction defined at the start.
For completeness, write $V=r\psi$ and $N=|V|^2+|V_y/w|^2$.
The reduced potential is $ff_r/r$. Its normalized absolute
integral to infinity is $w/(2z^2)$, so $N\le 2\exp(w/(2z^2))$.
For $z\ge1$ this gives
$$
 |C_1|^2+|C_2|^2\le (1+z+z^2)N\le 2z^2+10z,
$$
using $w\le z$ and $e^{1/(2z)}\le1+1/z$.
Flux yields $|C_1+iC_2|^2\le10z$. For $z\le1$, inward
contraction from $z=1$ gives $\|C\|\le\sqrt{12}$.

Since $2z|L_P|=|C_1+iC_2|$, the resulting bounds are
$|L_P|\le50/z$ for $z\le1$ and $|L_P|\le50/\sqrt z$ for $z\ge1$.
For the former use $|B_Y|\le x$ by incoming contraction and $|M|\ge t$
by flux, giving $|b|\le50/w$. For the latter, $|B_Y|\le |L_Y|$ and
$|B_P|^2-|L_P|^2=1$ give
$$
 |b|\le\frac{|L_P|}{|B_P|-|L_P|}
       =|L_P|(|B_P|+|L_P|)\le5050/\sqrt z .
$$
Together with $D\le1/(4w^2)$ these prove the displayed response
bound. They also agree with the estimates in
[TransitionEstimate.lean](../lean/HawkingRadiation/TransitionEstimate.lean).

The integral of $|v_c|$ on $(1,R)$ is $d$. For $r\ge R$,
$$
 |v_c|\le d(1+4d)/(r-1)^2+2R/r .
$$
The first term integrates to $1+4d$. Consequently
$\int_{z\le1}|v_c|\,dr\le 2+3\log(1/w)$ for $w<1$.
Also $\int_{z\ge1}|v_c|\,dr/\sqrt z\le6$, since the term $2R/r$
contributes at most $4R$ there. Thus for $\gamma=4\pi$,
$$
 |F(k)|\le \frac{30300\gamma}{k}
 +\mathbf{1}_{k<\gamma}\frac{50\gamma^2}{k^2}\left(2+3\log(\gamma/k)\right).
$$
The estimates also bound the absolute double integral, justifying
the interchange of the two integrations.

At the lower end use $e^k-1\ge k$ and $\log(\gamma/\kappa)<80$. At the
upper end use $(e^k-1)^{-1}\le e^{-k}/(1-e^{-42})$. The code verifies
the two bounds separately,
$$
 \begin{aligned}
 |K_{\rm low}|&\le\frac{15}{\pi^4}
 \left[50\gamma^2\kappa(5+3\cdot80)+15150\gamma\kappa^2\right]<10^{-28},\\
 |K_{\rm high}|&\le\frac{15}{\pi^4}\,
 \frac{30300\gamma(42^2+2\cdot42+2)}{e^{42}-1}<10^{-10}.
 \end{aligned}
$$
