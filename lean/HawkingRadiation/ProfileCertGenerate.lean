import HawkingRadiation.ProfileCertRate
import HawkingRadiation.PackGenerate
import HawkingRadiation.PackRun
import HawkingRadiation.PackPanel

/-! # Trial wave polynomials for a layer

The recurrence uses truncated fixed-point convolutions. It can discard
small terms in the proposal because the check uses the complete rate and
bounds every coefficient of the resulting residual. -/

namespace HawkingRadiation.ProfileCert.Panel

def weight (p : ℤ × ℤ) := Pack.rowCode p.1 p.2

def weights (q : Panel) (f : Pack.Bin) : List ℤ :=
  let v := q.turn f.a f.b 0 q.T
  let small (p : ℤ × ℤ) := p.1.natAbs < 2^22 && p.2.natAbs < 2^22
  ((v.reverse.dropWhile small).reverse).map weight

def convolve : List ℤ → List ℤ → ℤ
  | b::bs,p::ps => b*p + convolve bs ps
  | _,_ => 0

/-- Propose four real rows at once, with a spare frequency slot
between successive components. The final accuracy check uses the
separate components after this approximate rounding. -/
def trunc4 (n i : ℕ) (u : ℤ) : ℤ :=
  let v := Pack.ones Pack.base n
  let k := Pack.bits*(n+1)
  let pair := v + (v <<< k)
  let rep := pair + (pair <<< (2*k))
  let off := rep <<< 138
  let mask := rep * (2^139 - 1)
  let t := ((2^100:ℕ)+i/2) / i
  let y := ((u.natAbs * t + (off <<< 212)) >>> 212) &&& mask
  let w := (↑y:ℤ) - ↑off
  if u < 0 then -w else w

/-- Split into two signed blocks on the nearest power-of-two grid. -/
def sep (k : ℕ) (z : ℤ) : ℤ × ℤ :=
  let M := (1:ℕ) <<< k
  let m := M >>> 1
  let t := z.natAbs + m
  let y : ℤ := ↑(t >>> k)
  let x : ℤ := ↑(t &&& (M-1))-↑m
  if z < 0 then (-x,-y) else (x,y)

def unroll (n : ℕ) (p q : ℤ) : Pack.State :=
  let k := Pack.bits*(n+1)
  let u := sep k p
  let v := sep k q
  ⟨u.1,u.2,v.1,v.2⟩

/-- The two current complex entries are p and q. Store the combinations
(q,−p) needed by the next convolution, each as one integer. -/
def expand (n : ℕ) (a c : ℤ) (b : List ℤ) :
    ℕ → ℕ → ℤ → ℤ → List ℤ → List Pack.State
  | 0,_,p,q,_ => [unroll n p q]
  | m+1,i,p,q,ps =>
    let zs := (q-Pack.jump n 2 p) :: ps
    let r := a*i
    let t := convolve b zs - r*p - Pack.jump n 2 ((r+c)*q)
    let w := sep (Pack.bits*(n+1)*2) (trunc4 n (i+1) t)
    unroll n p q :: expand n a c b m (i+1) w.1 w.2 zs

/-- With m = 0 choose the order two above the number of significant
turning coefficients. A positive m prescribes the exact trial order. -/
def propose (n m : ℕ) (f : Pack.Bin) (q : Panel) (s : Pack.State) : List Pack.State :=
  let p := s.a+Pack.rowShift n s.b
  let t := s.c+Pack.rowShift n s.d
  let w := q.weights f
  let d := if m = 0 then w.length + 2 else m
  expand n ((Pack.unit:ℤ)*q.dr/q.r) (2*(Pack.unit:ℤ)*q.dr/q.r) w d 0 p t []

def apply (n m : ℕ) (f : Pack.Bin) (q : Panel) (s : Pack.State) : Option Pack.State :=
  let rows := q.propose n m f s
  if Pack.panel n (q.rate n f.a f.b) s rows then some (Pack.result n rows) else none

end HawkingRadiation.ProfileCert.Panel
