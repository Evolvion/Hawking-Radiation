import HawkingRadiation.FiniteReference
import HawkingRadiation.Saturation

/-! # Comparison through quadratic order

Separate the wave and inner-density estimates from the geometric
argument. The latter uses finite-temperature data throughout. The
result keeps a nonnegative remainder, giving rate information when
the quadratic comparison is saturated.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Support

structure CoreLimit (e : ℕ → Exterior) (t : ℕ → ℝ) : Prop where
  cold : Tendsto t atTop (𝓝 0)
  scale : ∀ n, (e n).τ = 4*π*t n
  moving : Tendsto (fun n => (e n).A (1+t n)) atTop (𝓝 AStar)
  fixed : Tendsto (fun n => alpha (e n)) atTop (𝓝 AStar)

variable {e : ℕ → Exterior} {t I J : ℕ → ℝ} {ρ : ℝ} {P : Exterior → ℝ}

theorem CoreLimit.subseq (c : CoreLimit e t) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    CoreLimit (e ∘ φ) (t ∘ φ) :=
  ⟨c.cold.comp hφ, fun n => c.scale (φ n), c.moving.comp hφ, c.fixed.comp hφ⟩

theorem CoreLimit.support (c : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Lower (fun n => (atCut (e n) ρ - atCut (reference (e n).τ) ρ - penalty *
      (excessPos (e n) ρ + (alpha (e n)-AStar)^2/8))/t n) 0 := by
  have he : Lower (fun n => excess (e n) ρ / t n) 0 :=
    endpoint_lower hρ c.cold c.scale c.moving c.fixed
  have hn : Lower (fun n => (excess (e n) ρ-excessPos (e n) ρ)/t n) 0 := by
    intro x hx
    filter_upwards [he _ hx] with n hh
    unfold excessPos
    rcases le_total (excess (e n) ρ) 0 with h | h
    · rwa [max_eq_right h,sub_zero]
    · rwa [max_eq_left h,sub_self,zero_div]
  have hs := hn.const_mul penalty_pos
  rw [mul_zero] at hs
  apply (hs.add_error (reference_cancel (by linarith : 6 ≤ ρ) c.cold c.scale c.fixed)).mono
  filter_upwards with n
  rw [← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (scale_pos c.scale n).le
  linarith only [atCut_support (e n) (show 1 ≤ ρ by linarith)]

/-- The comparing inner integrals are I on the candidate and J on
the actual smooth reference at exactly the same temperature. -/
def WaveDifference (e : ℕ → Exterior) (t : ℕ → ℝ) (P : Exterior → ℝ)
    (ρ : ℝ) (I J : ℕ → ℝ) : Prop :=
  Lower (fun n => (P (e n) - P (reference (e n).τ) -
    t n*seriesMoment*((e n).Mg ρ-(reference (e n).τ).Mg ρ) - (I n-J n))/(t n)^2) 0

def InnerComparison (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ : ℝ) (I J : ℕ → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    Lower (fun n => (I n-J n - t n*(12*π-2*seriesMoment)*
      (1/alpha (e n)-1/alpha (reference (e n).τ)) + η*t n*excessPos (e n) ρ)/(t n)^2) 0

def remainder (e : Exterior) (ρ : ℝ) :=
  penalty * (excessPos e ρ/2 + (alpha e-AStar)^2/8)

theorem remainder_nonneg (e : Exterior) (ρ : ℝ) : 0 ≤ remainder e ρ := by
  have he : 0 ≤ excessPos e ρ := le_max_right _ _
  exact mul_nonneg penalty_pos.le (by positivity)

/-- Retain half of the excess penalty and all of the lapse penalty. -/
theorem CoreLimit.comparison (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hw : WaveDifference e t P ρ I J) (hi : InnerComparison e t ρ I J) :
    Lower (fun n => (P (e n)-P (reference (e n).τ)-t n*remainder (e n) ρ)/(t n)^2) 0 := by
  have hl := ((Lower.add hw (hi (penalty/2) (half_pos penalty_pos))).add (c.support hρ))
  rw [add_zero,add_zero] at hl
  apply hl.mono
  filter_upwards with n
  apply le_of_eq
  have ht := scale_pos c.scale n
  unfold remainder atCut cost
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem CoreLimit.quadratic (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hw : WaveDifference e t P ρ I J) (hi : InnerComparison e t ρ I J) :
    Lower (fun n => (P (e n)-P (reference (e n).τ))/(e n).τ^2) 0 := by
  have hh := (c.comparison hρ hw hi).mul_nonneg (by positivity : 0 ≤ 1/(4*π)^2)
  rw [zero_mul] at hh
  apply hh.mono
  filter_upwards with n
  rw [div_mul_div_comm, mul_one]
  conv_rhs => rhs; rw [c.scale,mul_pow,mul_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_self _ (mul_nonneg (scale_pos c.scale n).le (remainder_nonneg _ _))

/-- Quadratic saturation forces a smaller lapse error than the
preliminary logarithmic rate. -/
theorem CoreLimit.quadratic_rigidity (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hw : WaveDifference e t P ρ I J) (hi : InnerComparison e t ρ I J)
    (hs : Tendsto (fun n => (P (e n)-P (reference (e n).τ))/(t n)^2) atTop (𝓝 0)) :
    Tendsto (fun n => excessPos (e n) ρ/t n) atTop (𝓝 0) ∧
    Tendsto (fun n => (alpha (e n)-AStar)^2/t n) atTop (𝓝 0) := by
  have hh := (c.comparison hρ hw hi).squeeze hs (by
    filter_upwards with n
    exact div_le_div_of_nonneg_right
      (sub_le_self _ (mul_nonneg (scale_pos c.scale n).le (remainder_nonneg _ _)))
      (sq_nonneg _))
  have hz : Tendsto (fun n => (excessPos (e n) ρ/2 + (alpha (e n)-AStar)^2/8)/t n)
      atTop (𝓝 0) := by
    have hu := (hs.sub hh).div_const penalty
    rw [sub_self, zero_div] at hu
    apply hu.congr'
    filter_upwards with n
    have ht := scale_pos c.scale n
    have hp := penalty_pos
    unfold remainder
    field_simp
    ring
  have he (n : ℕ) : 0 ≤ excessPos (e n) ρ := le_max_right _ _
  constructor
  · have hu := hz.const_mul 2
    rw [mul_zero] at hu
    refine tendsto_const_nhds.squeeze hu
      (fun n => div_nonneg (he n) (scale_pos c.scale n).le) ?_
    intro n
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [sq_nonneg (alpha (e n)-AStar)])
      (scale_pos c.scale n).le
  · have hu := hz.const_mul 8
    rw [mul_zero] at hu
    refine tendsto_const_nhds.squeeze hu
      (fun n => div_nonneg (sq_nonneg _) (scale_pos c.scale n).le) ?_
    intro n
    dsimp only
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith [he n]) (scale_pos c.scale n).le

end HawkingRadiation
