import HawkingRadiation.ColdWallCheckerData
import HawkingRadiation.WarmExp

/-! # Integer arithmetic for real frequency boxes -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

/-- A signed interval is the difference of two nonnegative intervals. -/
abbrev Band := Box × Box

def zero : Box := (0,0)
def positive (x : Box) : Band := (x,zero)
def exactNat (n : ℕ) : Box := ratio unit n 1000000
def add (x y : Band) : Band := (plus x.1 y.1,plus x.2 y.2)
def neg (x : Band) : Band := (x.2,x.1)
def sub (x y : Band) : Band := add x (neg y)
def scale (x : Band) (n m : ℕ) : Band := (ratio x.1 n m,ratio x.2 n m)
def mul (x y : Band) : Band :=
  (plus (times x.1 y.1) (times x.2 y.2),plus (times x.1 y.2) (times x.2 y.1))
def clamp (x : Band) : Band := (minus x.1 x.2,minus x.2 x.1)
def lower (x : Band) : Box := minus x.1 x.2
def sqB (x : Box) : Box := times x x
def minB (x y : Box) : Box := (min x.1 y.1,min x.2 y.2)
def singleton (x : ℕ) : Box := (x,x)
def le (x y : Box) := decide (x.2 ≤ y.1)

/-- Backward evaluation of the normalized cosine and sinc series. The
unknown last tail is in [0,1] and each earlier tail has a positive sign. -/
def hornerTail (a b m : ℕ) : ℕ → Box
  | 0 => (0,S)
  | j+1 => minus unit (ratio (hornerTail a b (m+2) j) (a*a) (b*b*(m+1)*(m+2)))

def trig (a b m : ℕ) : Band :=
  clamp (unit,ratio (hornerTail a b (m+2) 24) (a*a) (b*b*(m+1)*(m+2)))

abbrev Pair := Band × Band
abbrev Matrix := Pair × Pair

def transfer (K r R h : ℕ) : Matrix :=
  let a := K*(R-r)
  let b := h*1000000
  let c := trig a b 0
  let j := trig a b 1
  let s := scale j a b
  let w := clamp (scale (sub c j) b a)
  let u := scale j (R-r) R
  let v := scale s r R
  ((add (scale c r R) u,v),
   (sub (scale w ((R-r)^2) (R^2)) v,scale (sub c u) r R))

def advance (B : Matrix) (X : Pair) : Pair :=
  (add (mul B.1.1 X.1) (mul B.1.2 X.2),
   add (mul B.2.1 X.1) (mul B.2.2 X.2))

def companion (K r R h : ℕ) : Pair :=
  let a := K*(R-r)
  let b := h*1000000
  let z := neg (scale (trig a b 0) 1000000000000 (h*R))
  let p := sub (scale (scale (trig a b 1) a b) 1000000000000 (h*R))
    (scale z (h*1000000) (K*R))
  (z,p)

structure State where
  R : ℕ
  h₁ : ℕ
  v : ℕ
  X : Pair
  Y : Pair

def panel (K r R h : ℕ) :=
  decide (r < R) && decide (0 < h) && decide (100*K*(R-r) ≤ 281*h*1000000)

def proceed (K : ℕ) (u : State) : List Slab → Option State
  | [] => some u
  | (R,h,v)::xs =>
    let B := transfer K u.R R h
    let X := advance B u.X
    if panel K u.R R h && decide (0 < (lower X.1).1) then
      proceed K ⟨R,u.h₁,v,X,advance B u.Y⟩ xs
    else none

def run (l A K : ℕ) : List Slab → Option State
  | [] => none
  | (R,h,v)::xs =>
    let X := advance (transfer K l R h) (positive unit,positive zero)
    if panel K l R h && decide (A ≤ R) && decide (0 < (lower X.1).1) then
      proceed K ⟨R,h,v,X,companion K l R h⟩ xs
    else none

def tBound (l A : ℕ) (u : State) : Box :=
  let Z := mul u.Y.1 (positive (recip (lower u.X.1)))
  let f (r : ℕ) := lower (add (positive (ratio unit 1000000 u.h₁)) (scale Z r 1000000))
  singleton (max (f l).2 (f A).2)

def qBound (l : ℕ) : Box :=
  if l = 0 then exactNat 193000
  else minB (exactNat 193000) (sqB (ratio unit 8760 l))

def low (l A c₀ K cost : ℕ) (slabs : List Slab) : Bool :=
  match run l A K slabs with
  | none => false
  | some u =>
    let p := singleton (lower u.X.1).1
    let T := tBound l A u
    let k := exactNat K
    let R := exactNat u.R
    le (exactNat 538000) p &&
    le (times k R) (exactNat 1200000) &&
    le (plus (times (times T k) (exactNat A)) (ratio (qBound l) 2 1)) (exactNat 400000) &&
    le (sqB (times T k)) (exactNat c₀) &&
    le (exactNat 882000) (times (times (times (sqB p) p) (sqB (sqB R))) (exactNat cost)) &&
    le (times k (exactNat A)) (exactNat 330000)

/-- Test the radical by comparing the squares after a separate sign check. -/
def budget (x T H q K rhs : Box) : Bool :=
  let ρ := minB unit (plus (exactNat 410000) (ratio (sqB x) 82 100))
  let s := plus q (ratio (times (times ρ H) (sqB x)) 1 2)
  let d := plus (times (times (sqB x) (sqB ρ)) (sqB T)) (sqB s)
  let c := times (plus (times ρ (sqB T)) (times H s)) (sqB K)
  le c rhs && le (times (sqB (times H (sqB K))) d) (sqB (minus rhs c))

def test (l A c₀ c₂ k K : ℕ) (u : State) : Bool :=
  let x := times (exactNat K) (exactNat A)
  let T := tBound l A u
  let R := times (exactNat k) (exactNat u.R)
  let p := lower u.X.1
  let f := sqB (exactNat k)
  let rhs := plus (exactNat c₀) (times (times (exactNat c₂) f)
    (plus unit (ratio f 1 50)))
  let d := times (decay u.v k) (sqB (times R p))
  let e := times (sqB (sqB R)) (sqB p)
  let b (H : Box) := budget x T H (qBound l) (exactNat K) rhs
  (decide (1 ≤ d.1) && b (recip d)) ||
    (le (times (exactNat K) (exactNat u.R)) (exactNat 1200000) && decide (1 ≤ e.1) && b (times (sqB (exactNat 3230000)) (recip e)))

def mid (l A c₀ c₂ k K n : ℕ) (slabs : List Slab) : Bool :=
  match run l A K (slabs.take n) with
  | none => false
  | some u => test l A c₀ c₂ k K u

def sweep (l A c₀ c₂ k : ℕ) (slabs : List Slab) : List Bin → Bool
  | [] => decide (26000000 ≤ k)
  | (K,n)::xs => decide (k ≤ K) && mid l A c₀ c₂ k K n slabs && sweep l A c₀ c₂ K slabs xs

def check (l A c₀ c₂ K cost : ℕ) (slabs : List Slab) (bins : List Bin) : Bool :=
  decide (0 < K) && decide (K < 26000000) && low l A c₀ K cost slabs && sweep l A c₀ c₂ K slabs bins

end HawkingRadiation.Uniform.ColdWall.Checker
