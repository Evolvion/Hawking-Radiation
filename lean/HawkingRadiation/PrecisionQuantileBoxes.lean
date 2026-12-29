import HawkingRadiation.PrecisionQuantileTests
import HawkingRadiation.WarmExp

/-! # Fixed-point evaluation of the tail moments -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Quartile

open HawkingRadiation.Uniform.Warm

/-- All input endpoints have 17 decimal places. -/
def cut (a : ℕ) := (a:ℝ)/10^17

def xBox (a : ℕ) := ratio unit a (10^17)
def zBox (a : ℕ) := decay a (10^17)

def power (X : Box) : ℕ → Box
  | 0 => unit
  | j+1 => times (power X j) X

def poly (X : Box) (a : ℕ) : ℕ → Box
  | 0 => ratio unit 1 a
  | j+1 => ratio (plus (power X (j+1)) (ratio (poly X a j) (j+1) 1)) 1 a

def subtotal (X Z : Box) (j : ℕ) : ℕ → Box
  | 0 => (0,0)
  | n+1 => plus (subtotal X Z j n) (times (poly X (n+1) (j+3)) (power Z (n+1)))

def momentBox (a j : ℕ) :=
  let v := subtotal (xBox a) (zBox a) j 32
  (v.1,(ratio v (10^24) (10^24-1)).2)

variable {a j n : ℕ} {X Z : Box} {x : ℝ}

lemma x_ok (a : ℕ) : Encl (xBox a) (cut a) := by
  simpa only [xBox,cut,one_mul,Nat.cast_pow,Nat.cast_ofNat] using Encl.one.scale a
    (by decide : 0 < 10^17)

lemma z_ok (a : ℕ) : Encl (zBox a) (exp (-cut a)) := by
  simpa only [zBox,cut,Nat.cast_pow,Nat.cast_ofNat] using
    decay_ok (a := a) (by decide : 0 < 10^17)

lemma power_ok (h : Encl X x) (j : ℕ) : Encl (power X j) (x^j) := by
  induction j with
  | zero => rw [power,pow_zero]; exact Encl.one
  | succ j ih => rw [power,pow_succ]; exact ih.mul h

lemma poly_ok (h : Encl X x) (ha : 0 < a) (j : ℕ) :
    ∃ c : ℝ, Encl (poly X a j) c ∧ term a j x = c*exp (-(a*x)) := by
  induction j with
  | zero =>
    have hh := Encl.one.scale 1 ha
    refine ⟨_,hh,?_⟩
    rw [term]
    push_cast
    ring
  | succ j ih =>
    obtain ⟨c,hc,he⟩ := ih
    have hh := ((power_ok h (j+1)).add (hc.scale (j+1) (by decide : 0 < 1))).scale 1 ha
    refine ⟨_,hh,?_⟩
    rw [term,he]
    push_cast
    ring

lemma subtotal_ok (hx : Encl X x) (hz : Encl Z (exp (-x))) (j n : ℕ) :
    Encl (subtotal X Z j n) (approx j n x) := by
  induction n with
  | zero => simp [subtotal,approx,Encl.zero]
  | succ n ih =>
    obtain ⟨c,hc,he⟩ := poly_ok hx (Nat.succ_pos n) (j+3)
    rw [approx,Finset.sum_range_succ,subtotal]
    have hd := hc.mul (power_ok hz (n+1))
    rw [← exp_nat_mul,mul_neg,← he,Nat.cast_succ] at hd
    exact ih.add hd

private lemma relative_box {B : Box} {s t : ℝ} (hh : Encl B s)
    (he : s ≤ t ∧ t ≤ s*10^24/(10^24-1)) :
    Encl (B.1,(ratio B (10^24) (10^24-1)).2) t := by
  have hu := hh.scale (10^24) (by decide : 0 < 10^24-1)
  rw [Nat.cast_sub (by decide : 1 ≤ 10^24)] at hu
  simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at hu
  exact ⟨hh.1.trans he.1,he.2.trans hu.2⟩

theorem moment_ok (ha : 2 ≤ cut a) (j : ℕ) :
    Encl (momentBox a j) (tail j (cut a)) :=
  relative_box (subtotal_ok (x_ok a) (z_ok a) j 32) (approx_bound ha j)

end HawkingRadiation.Spectrum.Quartile
