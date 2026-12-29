import HawkingRadiation.WaveCertCoreData

/-! # Trial series at the inner endpoint -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

/-- The nonzero eigenspace of J+i is divided by j−2 i β(x).
Each candidate coefficient is checked afterwards via the polynomial
residual, independently of this approximate inverse. -/
def geometric (c s t : ℤ) : ℕ → ℤ → ℤ → ℤ × ℤ
  | 0,_,_ => (0,0)
  | n+1,a,b =>
    let z := geometric c s t n ((c*a-s*b)/t) ((c*b+s*a)/t)
    (a+base*z.1,b+base*z.2)

def reciprocal (n j : ℕ) (u v : ℤ) : ℤ × ℤ :=
  let a := (j:ℤ)*unit
  let b := 2*u
  let t := a^2+b^2
  geometric (-2*v*b) (2*v*a) t n (a*unit^2/t) (b*unit^2/t)

structure CoreRec where
  center : ℤ
  width : ℤ
  a1 : ℤ
  a2 : ℤ
  b1 : ℤ
  b2 : ℤ
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  s0 : ℤ
  s1 : ℤ
  f0 : ℤ
  f1 : ℤ
  f2 : ℤ

def CoreData.recursion (r : CoreData) : CoreRec :=
  let b (q : ℚ) := rowCode (fixed (q*r.c)) (fixed (q*r.d))
  let f (q : ℚ) := rowCode (fixed (q*r.e)) (fixed (q*r.f))
  let l := r.h+r.t
  let k := r.h*r.t
  ⟨fixed r.c,fixed r.d,fixed l,fixed k,b l,b k,
   b (2*r.h-r.t),b (3*r.h^2-k),b (r.h^3),fixed (2*r.h),fixed (2*k),f 1,f l,f k⟩

def CoreRec.next (r : CoreRec) (n i : ℕ) (u v w s t p : State) : State :=
  let j := i+1
  let inv := reciprocal n j r.center r.width
  let x := r.a1*i
  let y := r.a2*(i-1:ℕ)
  let K (a b : ℤ) := r.b1*a+r.b2*b
  let J (a b c d e f : ℤ) := r.c0*a+r.c1*b+r.c2*c+r.f0*d+r.f1*e+r.f2*f
  let A := K (u.c-u.b) (v.c-v.b) + J u.c v.c w.c s.c t.c p.c - x*u.a - y*v.a
  let B := K (u.d+u.a) (v.d+v.a) + J u.d v.d w.d s.d t.d p.d - x*u.b - y*v.b
  let C := K (-u.a-u.d) (-v.a-v.d) - J u.a v.a w.a s.a t.a p.a -
    (x+r.s0)*u.c - (y+r.s1)*v.c
  let D := K (-u.b+u.c) (-v.b+v.c) - J u.b v.b w.b s.b t.b p.b -
    (x+r.s0)*u.d - (y+r.s1)*v.d
  let S := truncate n (2*j) (A-D)
  let T := truncate n (2*j) (B+C)
  let V := truncate n 1 (A+D)
  let W := truncate n 1 (B-C)
  let G := truncate n 2 (V*inv.1-W*inv.2)
  let H := truncate n 2 (V*inv.2+W*inv.1)
  ⟨S+G,T+H,T-H,G-S⟩

def CoreRec.build (r : CoreRec) (n : ℕ) : ℕ → ℕ → State → State → State →
    List State → State → State → List State
  | 0,_,u,_,_,_,_,_ => [u]
  | m+1,i,u,v,w,source,t,p =>
    let s := source.headD State.zero
    let x := r.next n i u v w s t p
    u :: r.build n m (i+1) x u v source.tail s t

def coreFree : State := ⟨unit,0,0,-(unit:ℤ)⟩

def CoreData.propose (r : CoreData) (n m : ℕ) (u : State) (source : List State := []) :=
  r.recursion.build n m 0 u State.zero State.zero source State.zero State.zero

def CoreData.accept (r : CoreData) (n : ℕ) (rows : List State) (u : State)
    (source : Pack.Path := Pack.Path.zero) : Bool :=
  let p := path n rows
  rows.length ≤ 14 && r.fit && thin p n && p.first == u &&
    p.last.stored n && (r.packed n).check n p source

def CoreData.test (r : CoreData) (n m : ℕ) :=
  r.accept n (r.propose n m coreFree) coreFree

def CoreData.dual (r : CoreData) (n m : ℕ) :=
  let v := r.propose n m coreFree
  r.accept n v coreFree && r.accept n (r.propose n m State.zero v) State.zero (path n v)

def CoreData.result (r : CoreData) (n m : ℕ) := (path n (r.propose n m coreFree)).last

def CoreData.tangent (r : CoreData) (n m : ℕ) :=
  let v := r.propose n m coreFree
  (path n (r.propose n m State.zero v)).last

end HawkingRadiation.WaveCert
