import HawkingRadiation.PackPath

/-! # Constructing possible polynomial witnesses

The generator proposes trial data. No rounding property or accuracy of this
algorithm is used in any proof. The separate check of the actual trial
polynomial, including every discarded high term in the residual, is decisive. -/

namespace HawkingRadiation.Pack

structure Cubic where
  a1 : ℤ
  a2 : ℤ
  a3 : ℤ
  b0 : ℤ
  b1 : ℤ
  b2 : ℤ
  b3 : ℤ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  f0 : ℤ
  f1 : ℤ
  f2 : ℤ

def digits (n j : ℕ) (u : ℤ) : ℤ :=
  let b := stride n
  let m := b^j
  let t := (u + m/2)/m
  (t+b/2)%b - b/2

def cubic (n : ℕ) (r : Rate) : Cubic :=
  ⟨digits n 1 r.lead, digits n 2 r.lead, digits n 3 r.lead,
   digits n 0 r.turn,digits n 1 r.turn,digits n 2 r.turn,digits n 3 r.turn,
   digits n 0 r.damp,digits n 1 r.damp,digits n 2 r.damp,
   digits n 0 r.force,digits n 1 r.force,digits n 2 r.force⟩

/-- Shift the frequency coefficients together and keep only n positions. -/
def truncate (n j : ℕ) (u : ℤ) : ℤ :=
  let rep := ones base n
  let off := rep * 2^138
  let mask := rep * (2^139 - 1)
  let t := ((2^100:ℕ)+j/2) / j
  let y := ((u.natAbs * t + off * 2^212) >>> 212) &&& mask
  let w := (↑y:ℤ) - ↑off
  if u < 0 then -w else w

def Cubic.term (r : Cubic) (n i : ℕ) (u v w z f g h : State) : State :=
  let da := r.a1*i
  let db := r.a2*(i-1:ℕ)
  let dc := r.a3*(i-2:ℕ)
  let ea := r.c0+da
  let eb := r.c1+db
  let ec := r.c2+dc
  let col (a b c d x y t : ℤ) := r.b0*a+r.b1*b+r.b2*c+r.b3*d+r.f0*x+r.f1*y+r.f2*t
  ⟨truncate n (i+1) (col u.c v.c w.c z.c f.c g.c h.c - (da*u.a+db*v.a+dc*w.a)),
   truncate n (i+1) (col u.d v.d w.d z.d f.d g.d h.d - (da*u.b+db*v.b+dc*w.b)),
   truncate n (i+1) (-col u.a v.a w.a z.a f.a g.a h.a - (ea*u.c+eb*v.c+ec*w.c)),
   truncate n (i+1) (-col u.b v.b w.b z.b f.b g.b h.b - (ea*u.d+eb*v.d+ec*w.d))⟩

def Cubic.build (r : Cubic) (n : ℕ) : ℕ → ℕ →
    State → State → State → State → List State → State → State → List State
  | 0,_,u,_,_,_,_,_,_ => [u]
  | j+1,i,u,v,w,z,source,g,h =>
    let f := source.headD State.zero
    let c := r.term n i u v w z f g h
    u :: r.build n j (i+1) c u v w source.tail f g

def propose (n m : ℕ) (r : Rate) (s : State) (source : List State := []) : List State :=
  (cubic n r).build n m 0 s State.zero State.zero State.zero source State.zero State.zero

end HawkingRadiation.Pack
