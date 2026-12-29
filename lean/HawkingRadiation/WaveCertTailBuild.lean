import HawkingRadiation.WaveCertTailError

/-! # Trial Laurent series, without an assumption about the recurrence -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

/-- The numerically proposed series and its rounded row pass separate
differential residual, storage and endpoint checks. The recursion below
is not part of the mathematical error estimate. -/
def Band.inverse (z : Band) : ℕ → ℤ → ℤ
  | 0,_ => 0
  | i+1,u => u + base*z.inverse i ((-z.width*u)/z.center)

def approach (z : Band) (n : ℕ) := z.inverse n ((unit:ℤ)^2/z.center)

def TailData.step (d : TailData) (n j : ℕ) (inv : ℤ)
    (u v w s t : ℤ × ℤ) : ℤ × ℤ :=
  let l := (j-1:ℕ)
  let A := (unit:ℤ)*j*l
  let B := -d.α*l*l
  let C := d.γ*l*(j-2:ℕ)
  let D := -d.a*l*l
  let E := d.b*l*(j-2:ℕ)
  let f (u v w s t : ℤ) :=
    truncate n (2*j) (inv*truncate n 1 (A*u+B*v+C*w+D*s+E*t))
  (f u.2 v.2 w.2 s.2 t.2,-f u.1 v.1 w.1 s.1 t.1)

def TailData.build (d : TailData) (n : ℕ) (inv : ℤ) :
    ℕ → ℕ → ℤ × ℤ → ℤ × ℤ → ℤ × ℤ → List (ℤ × ℤ) → ℤ × ℤ → ℤ × ℤ → List (ℤ × ℤ)
  | 0,_,u,_,_,_,_,_ => [u]
  | m+1,j,u,v,w,source,s,t =>
    let g := d.step n j inv u v w s t
    u :: d.build n inv m (j+1) g u v source.tail (source.headD (0,0)) s

def TailData.propose (d : TailData) (n m : ℕ) (a : ℤ)
    (src : List (ℤ × ℤ) := []) : List (ℤ × ℤ) :=
  d.build n (approach d.z n) m 1 (a,0) (0,0) (0,0) src (0,0) (0,0)

def rounded (n : ℕ) (s : State) : State :=
  ⟨truncate n 1 s.a,truncate n 1 s.b,truncate n 1 s.c,truncate n 1 s.d⟩

def TailData.out (d : TailData) (n : ℕ) (p : Trace) (q : Trace := .blank) :=
  rounded n (d.edge p q)

def TailData.accept (d : TailData) (n : ℕ) (rows : List (ℤ × ℤ)) (a : ℤ)
    (q : Trace := .blank) : Bool :=
  let p := issue n rows
  let s := d.edge p q
  rows.length ≤ 80 && d.fit && p.check n 80 a && d.res n p q && endCheck n s (rounded n s)

def TailData.test (d : TailData) (n m : ℕ) : Bool :=
  d.accept n (d.propose n m unit) unit

def TailData.dual (d : TailData) (n m : ℕ) : Bool :=
  let rows := d.propose n m unit
  let p := issue n rows
  d.accept n rows unit && d.accept n (d.propose n m 0 rows) 0 p

end HawkingRadiation.WaveCert
