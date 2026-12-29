import HawkingRadiation.PackMask
import HawkingRadiation.WaveCertBasic

/-! # Dyadic, frequency-dependent states for radial transfer -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open WaveCert

/-- Fixed point denominator, and maximum integer magnitude per coefficient. -/
def unit : ℕ := 2^112
def limit : ℕ := 2^144
def bits : ℕ := 352
def base : ℕ := radix bits

theorem unit_pos : (0:ℝ) < unit := by unfold unit; positivity
theorem bits_pos : 0 < bits := by decide
theorem limit_ok : 2*limit ≤ base := by decide +kernel

/-- Each component is a signed integer evaluation at 'base' of its
integer-coefficient polynomial in the normalized frequency variable. -/
structure State where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Entry (z : ℤ) (n : ℕ) (x v : ℝ) : Prop :=
  ∃ p : Un, Fits p n limit ∧ atInt base p = z ∧ atReal x p / unit = v

structure State.Valid (s : State) (n : ℕ) (x : ℝ) (u : Vec) : Prop where
  a : Entry s.a n x u.1.re
  b : Entry s.b n x u.1.im
  c : Entry s.c n x u.2.re
  d : Entry s.d n x u.2.im

variable {z : ℤ} {n m : ℕ} {x u v : ℝ}

theorem Entry.unique (hu : Entry z n x u) (hv : Entry z m x v) : u = v := by
  obtain ⟨p,hp,he,h⟩ := hu
  obtain ⟨q,hq,hf,g⟩ := hv
  rw [← h, ← g,hp.unique hq (by decide +kernel) (he.trans hf.symm)]

theorem Entry.weaken (h : Entry z n x u) (hn : n ≤ m) : Entry z m x u := by
  obtain ⟨p,hp,he,h⟩ := h
  exact ⟨p,hp.weaken hn le_rfl,he,h⟩

theorem Entry.zero (n : ℕ) (x : ℝ) : Entry 0 n x 0 :=
  ⟨0,Fits.zero _ _,by simp,by simp⟩

theorem Entry.add {l : ℤ} (hu : Entry z n x u) (hv : Entry l n x v)
    (hh : clip bits n limit (z+l) = z+l) : Entry (z+l) n x (u+v) := by
  obtain ⟨p,hp,rfl,rfl⟩ := hu
  obtain ⟨q,hq,rfl,rfl⟩ := hv
  refine ⟨p+q,(hp.add hq).checked bits_pos limit_ok (by decide +kernel) ?_,map_add ..,?_⟩
  · rw [map_add]
    exact hh
  rw [map_add,add_div]

theorem Entry.checked (hc : clip bits n limit z = z) (x : ℝ) : ∃ v, Entry z n x v := by
  obtain ⟨p,hp,he⟩ := clip_exists bits_pos limit_ok n z
  exact ⟨_,p,hp,he.trans hc,rfl⟩

theorem State.Valid.unique {s : State} {u v : Vec}
    (hu : s.Valid n x u) (hv : s.Valid m x v) : u = v :=
  Prod.ext (Complex.ext (hu.a.unique hv.a) (hu.b.unique hv.b))
    (Complex.ext (hu.c.unique hv.c) (hu.d.unique hv.d))

theorem State.Valid.weaken {s : State} {u : Vec}
    (hu : s.Valid n x u) (hn : n ≤ m) : s.Valid m x u :=
  ⟨hu.a.weaken hn,hu.b.weaken hn,hu.c.weaken hn,hu.d.weaken hn⟩

def State.zero : State := ⟨0,0,0,0⟩

theorem State.zero_valid (n : ℕ) (x : ℝ) : State.zero.Valid n x 0 :=
  ⟨Entry.zero _ _,Entry.zero _ _,Entry.zero _ _,Entry.zero _ _⟩

def State.stored (s : State) (n : ℕ) : Bool :=
  clip bits n limit s.a == s.a && clip bits n limit s.b == s.b &&
  clip bits n limit s.c == s.c && clip bits n limit s.d == s.d

theorem State.exists_valid {s : State} (h : s.stored n) (x : ℝ) :
    ∃ u, s.Valid n x u := by
  simp only [stored,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨a,ha⟩ := Entry.checked h.1.1.1 x
  obtain ⟨b,hb⟩ := Entry.checked h.1.1.2 x
  obtain ⟨c,hc⟩ := Entry.checked h.1.2 x
  obtain ⟨d,hd⟩ := Entry.checked h.2 x
  exact ⟨(⟨a,b⟩,⟨c,d⟩),ha,hb,hc,hd⟩

end HawkingRadiation.Pack
