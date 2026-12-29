import HawkingRadiation.ProfileCertPack

/-! # The finite tests for the lapse layer

Each panel uses the local variable y in [0,1] and x=l+h y. The five lists
are ordinary power coefficients in increasing order, all in units of S⁻¹.
They approximate χ, A, X=A²H/d, Y=A(B-r²-5rH), and d/g. The residual tests
clear all denominators and use signed packed coefficients. -/

namespace HawkingRadiation.ProfileCert

def S : ℤ := 2^192 * 100000
def bits : ℕ := 1535
def count : ℕ := 176
def tol : ℕ := 10^42

structure Box where
  c : ℤ
  d : ℤ
  L : ℤ
  τ : ℤ

structure Panel where
  l : ℤ
  h : ℤ
  r : ℤ
  dr : ℤ
  P : List ℤ
  A : List ℤ
  X : List ℤ
  Y : List ℤ
  T : List ℤ

structure State where
  coord : ℤ
  P : ℤ
  A : ℤ
  X : ℤ
  Y : ℤ
  deriving DecidableEq

namespace Series

def weighted (m : ℕ) : List ℤ → List ℤ
  | [] => []
  | a::p => ((m:ℤ)*a)::weighted (m+1) p

def diff (p : List ℤ) := weighted 1 p.tail

def bound (p : List ℤ) (l u : ℤ) : Bool :=
  let a := p.headD 0
  let c : ℤ := cost p.tail
  decide (l+c ≤ a) && decide (a+c ≤ u)

end Series

namespace Panel
open Block

def first (p : Panel) : State :=
  ⟨p.l,p.P.headD 0,p.A.headD 0,p.X.headD 0,p.Y.headD 0⟩

def last (p : Panel) : State :=
  ⟨p.l+p.h,p.P.sum,p.A.sum,p.X.sum,p.Y.sum⟩

def bounds (p : Panel) (b : Box) (pos : Bool) : Bool :=
  decide (0 < p.h) && decide (p.r*S = b.c*S+b.d*p.l) && decide (p.dr*S = b.d*p.h) &&
  (if pos then
     decide (0 ≤ p.l) && decide (p.l+p.h ≤ S) && Series.bound p.P (-S) (3*S/4)
   else
     decide (-S ≤ p.l) && decide (p.l+p.h ≤ 0) && Series.bound p.P (S/4) (2*S)) &&
  Series.bound p.A (S/2) (2*S) && Series.bound p.X (S/2) (128*S) &&
  Series.bound p.Y (-256*S) (256*S) && Series.bound p.T (-8*S) (8*S)

def small (v : Block) (a : ℤ) : Bool :=
  decide (0 ≤ a) && Block.check bits count (a.toNat / (count * tol)) v

def cutoff (p : Panel) (pos : Bool) : Bool :=
  let x := ofList bits [p.l,p.h]
  let P := ofList bits p.P
  let u := single (S*S)
  let f := u-x*x
  let g := u+x*x
  let k := if pos then p.l+p.h else p.l
  let a := S*S-k*k
  small (f*f*ofList bits (Series.diff p.P) + scale (2*p.h) (g*P*(single S-P))) (p.h*a*a)

def lapse (p : Panel) (b : Box) : Bool :=
  small (scale (S*S) (ofList bits (Series.diff p.A)) +
    scale b.L (ofList bits (Series.diff p.P)*ofList bits p.A)) (p.h*S*S)

def metricX (p : Panel) (b : Box) : Bool :=
  let r := ofList bits [p.r,p.dr]
  small (scale S (r*r*ofList bits (Series.diff p.X)) +
    scale (5*b.d*p.h) (r*ofList bits p.X) +
    scale (S*p.h) (ofList bits p.A*ofList bits p.Y)) (p.h*S*S*S)

def metricY (p : Panel) (b : Box) : Bool :=
  let r := ofList bits [p.r,p.dr]
  let A := ofList bits p.A
  small (scale (S*S*S) (A*r*ofList bits (Series.diff p.Y)) -
    scale (20*p.h*b.d*b.d*S) (r*ofList bits p.X) -
    scale (5*p.h*b.d*S*S) (A*ofList bits p.Y) +
    scale (2*p.h*b.d) (A*A*r*r)) (p.h*S*S*S*S*S)

def optical (p : Panel) : Bool :=
  small (ofList bits p.T*ofList bits p.X -
    ofList bits p.A*ofList bits [p.r,p.dr]) (S*S)

def check (p : Panel) (b : Box) (pos : Bool) : Bool :=
  bounds p b pos && cutoff p pos && lapse p b && metricX p b && metricY p b && optical p

end Panel
end HawkingRadiation.ProfileCert
