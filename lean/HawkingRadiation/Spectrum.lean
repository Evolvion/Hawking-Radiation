import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# First-order spectral shape

The independent variable is the scaled frequency `k = ω / T_H`. The spectral
corrections are in units of `τ = 4π r_h T_H`. All sign assertions about the
Planck functions are on the open positive half-line.
-/

noncomputable section

open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Spectrum

/-- The factor in the logarithmic derivative of the Planck law. -/
def q (k : ℝ) : ℝ := k * exp k / (exp k - 1)

/-- The normalized near-horizon contribution. -/
def b (k : ℝ) : ℝ := q k - 1 - k / 2

/-- First-order correction from the exterior mass and the core lapse. -/
def correction (μ A k : ℝ) : ℝ := μ * k / 4 + b k / A

/-- Coefficient of the change in shape after removing dilation. -/
def delta (μ A : ℝ) : ℝ := (2 / A - μ) / 4

lemma exp_sub_one_pos {k : ℝ} (hk : 0 < k) : 0 < exp k - 1 :=
  sub_pos.mpr (one_lt_exp_iff.mpr hk)

theorem q_eq {k : ℝ} (hk : 0 < k) : q k = k / (1 - exp (-k)) := by
  have he := (exp_sub_one_pos hk).ne'
  have he' : 1 - exp (-k) ≠ 0 :=
    (sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hk))).ne'
  rw [q, div_eq_div_iff he he', exp_neg]
  field_simp

theorem b_eq_coth {k : ℝ} (hk : 0 < k) :
    b k = k / 2 * (cosh (k / 2) / sinh (k / 2)) - 1 := by
  have he : exp (k / 2) ^ 2 = exp k := by
    rw [sq, ← exp_add, add_halves]
  have hpos := exp_pos (k / 2)
  have hd : 0 < exp (k / 2) ^ 2 - 1 := he.symm ▸ exp_sub_one_pos hk
  have hs : 0 < exp (k / 2) - (exp (k / 2))⁻¹ := by
    rw [sub_pos, inv_lt_iff_one_lt_mul₀ hpos]
    nlinarith
  rw [b, q, cosh_eq, sinh_eq, exp_neg, ← he]
  field_simp
  ring

theorem correction_eq (μ A k : ℝ) :
    correction μ A k = (q k - 1) / A - delta μ A * k := by
  unfold correction b delta
  ring

theorem correction_RN (k : ℝ) : correction 2 1 k = k / 2 + b k := by
  unfold correction
  ring

/-- A common positive numerator for the throat contribution and q''. -/
theorem shape_numer_pos {k : ℝ} (hk : 0 < k) :
    0 < (k - 2) * exp k + k + 2 := by
  let f (x : ℝ) := x - 2 + (x + 2) * exp (-x)
  have hmono : StrictMonoOn f (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0) (by unfold f; fun_prop)
    intro x hx
    rw [interior_Ici, mem_Ioi] at hx
    have d : HasDerivAt f (1 - (x + 1) * exp (-x)) x := by
      refine (((hasDerivAt_id' x).sub_const 2).add
        (((hasDerivAt_id' x).add_const 2).mul (hasDerivAt_id' x).neg.exp)).congr_deriv ?_
      simp only [Pi.neg_apply]
      ring
    rw [d.deriv, exp_neg, ← div_eq_mul_inv, sub_pos, div_lt_one (exp_pos x)]
    exact add_one_lt_exp hx.ne'
  have h : f 0 < f k := hmono (le_refl (0 : ℝ)) hk.le hk
  have hf : 0 < k - 2 + (k + 2) * (exp k)⁻¹ := by
    simpa [f, exp_neg] using h
  have hv := mul_pos hf (exp_pos k)
  rw [add_mul, mul_assoc, inv_mul_cancel₀ (exp_pos k).ne'] at hv
  linarith

theorem b_pos {k : ℝ} (hk : 0 < k) : 0 < b k := by
  rw [b, q]
  have h := shape_numer_pos hk
  have he := exp_sub_one_pos hk
  field_simp
  nlinarith

theorem b_lt_half {k : ℝ} (hk : 0 < k) : b k < k / 2 := by
  rw [b, q]
  have h := add_one_lt_exp hk.ne'
  have he := exp_sub_one_pos hk
  field_simp
  nlinarith

def qPrime (k : ℝ) : ℝ := exp k * (exp k - 1 - k) / (exp k - 1) ^ 2

def qSecond (k : ℝ) : ℝ :=
  exp k * ((k - 2) * exp k + k + 2) / (exp k - 1) ^ 3

theorem hasDerivAt_q {k : ℝ} (hk : 0 < k) : HasDerivAt q (qPrime k) k := by
  have he := (exp_sub_one_pos hk).ne'
  have d := Real.hasDerivAt_exp k
  refine (((hasDerivAt_id' k).mul d).fun_div (d.sub_const 1) he).congr_deriv ?_
  unfold qPrime
  simp only [Pi.mul_apply]
  ring

theorem hasDerivAt_qPrime {k : ℝ} (hk : 0 < k) :
    HasDerivAt qPrime (qSecond k) k := by
  have he := (exp_sub_one_pos hk).ne'
  have d := Real.hasDerivAt_exp k
  refine ((d.mul ((d.sub_const 1).sub (hasDerivAt_id' k))).fun_div
    ((d.sub_const 1).pow 2) (pow_ne_zero 2 he)).congr_deriv ?_
  unfold qSecond
  simp only [Pi.mul_apply, Pi.sub_apply, Pi.pow_apply, Nat.reduceSub, pow_one]
  field_simp
  ring

theorem qSecond_pos {k : ℝ} (hk : 0 < k) : 0 < qSecond k :=
  div_pos (mul_pos (exp_pos k) (shape_numer_pos hk)) (pow_pos (exp_sub_one_pos hk) 3)

theorem q_strictConvexOn : StrictConvexOn ℝ (Ioi 0) q := by
  apply strictConvexOn_of_deriv2_pos' (convex_Ioi 0)
    (fun _ hx => (hasDerivAt_q hx).continuousAt.continuousWithinAt)
  intro x hx
  have d : HasDerivAt (deriv q) (qSecond x) x := by
    apply (hasDerivAt_qPrime hx).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy
    exact (hasDerivAt_q hy).deriv
  change 0 < deriv (deriv q) x
  rw [d.deriv]
  exact qSecond_pos hx

theorem correction_continuousOn (μ A : ℝ) :
    ContinuousOn (correction μ A) (Ioi 0) := by
  intro x hx
  have hq := (hasDerivAt_q hx).continuousAt
  unfold correction b
  exact (by fun_prop : ContinuousAt (fun k => μ * k / 4 + (q k - 1 - k / 2) / A) x
    ).continuousWithinAt

theorem band_comparison {A k : ℝ} (μ : ℝ) (hA : 0 < A) (hA1 : A ≤ 1) (hk : 0 < k) :
    ((2 - μ) / 4 - (A⁻¹ - 1) / 2) * k ≤ correction 2 1 k - correction μ A k := by
  rw [correction_RN, correction, div_eq_mul_inv (b k) A]
  have h₁ : 0 ≤ A⁻¹ - 1 := sub_nonneg.mpr (one_le_inv₀ hA |>.mpr hA1)
  nlinarith [mul_nonneg h₁ (sub_nonneg.mpr (b_lt_half hk).le)]

/-- Coarse rational enclosures suffice for the strict gap at every frequency. -/
theorem band_gap {μ A k : ℝ} (hμ : μ ≤ 1.91655) (hA : 0.98203 ≤ A) (hA1 : A ≤ 1)
    (hk : 0 < k) : 0.011 * k < correction 2 1 k - correction μ A k := by
  have ha : 0 < A := by linarith
  have hi : A⁻¹ < 1.019 := (inv_lt_iff_one_lt_mul₀ ha).mpr (by linarith)
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_right (by linarith) hk)
    (band_comparison μ ha hA1 hk)

/-- We suppress the Planck normalizing constant as it cancels from ratios. -/
def p (k : ℝ) : ℝ := k ^ 3 / (exp k - 1)

theorem p_pos {k : ℝ} (hk : 0 < k) : 0 < p k :=
  div_pos (pow_pos hk 3) (exp_sub_one_pos hk)

theorem p_continuousAt {k : ℝ} (hk : 0 < k) : ContinuousAt p k :=
  (continuousAt_id.pow 3).div (Real.continuous_exp.continuousAt.sub continuousAt_const)
    (exp_sub_one_pos hk).ne'

/-- The gap persists after averaging over every nondegenerate positive band. -/
theorem band_gap_integral {μ A u v : ℝ} (hμ : μ ≤ 1.91655) (hA : 0.98203 ≤ A)
    (hA1 : A ≤ 1) (hu : 0 < u) (huv : u < v) :
    (∫ k in u..v, 0.011 * k * p k) <
      ∫ k in u..v, (correction 2 1 k - correction μ A k) * p k := by
  have sub : Icc u v ⊆ Ioi 0 := fun _ h => hu.trans_le h.1
  have hp : ContinuousOn p (Icc u v) :=
    fun _ h => (p_continuousAt (sub h)).continuousWithinAt
  have h₁ := (correction_continuousOn 2 1).mono sub
  have h₂ := (correction_continuousOn μ A).mono sub
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huv
    ((continuousOn_const.mul continuousOn_id).mul hp) ((h₁.sub h₂).mul hp)
    (fun _ h => (mul_lt_mul_of_pos_right (band_gap hμ hA hA1 (hu.trans h.1))
      (p_pos (hu.trans h.1))).le)
    ⟨u, left_mem_Icc.mpr huv.le, mul_lt_mul_of_pos_right (band_gap hμ hA hA1 hu) (p_pos hu)⟩

end HawkingRadiation.Spectrum
