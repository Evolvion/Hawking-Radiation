import HawkingRadiation.MomentPrice
import HawkingRadiation.MomentControl

/-! # Bounding the lost power before the geometric rate -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open Density HawkingRadiation.Inner

open HawkingRadiation.Uniform

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {ρ π₀ η : ℝ}

theorem actual_loss (c : CoreLimit e t) (hρ : 60 ≤ ρ) (ht : Trace e t ρ)
    (b : Inner.Base e t ρ) (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      Moment.price/2*t n*momentSeq e t ρ (offset ρ) n + leading (e n) (t n) ≤
        loss (e n) (t n) ρ + K*(t n)^2*scaleLog (t n) + η*t n*excessPos (e n) ρ := by
  have hp := (offset_pos hρ).le
  obtain ⟨B,hB,hs⟩ := ht.control.samples c b hρ hp
  obtain ⟨a,ha,hf⟩ := b.floor
  obtain ⟨K,hK,hh⟩ := Moment.retain_along c hρ hp ha hf (by linarith : 0 ≤ B)
    (hs.mono fun _ hn => ⟨hn.core,hn.cost⟩) hη
  obtain ⟨L,hL,hl⟩ := error_bound c hρ hp b ht.control ht.tolerance_limit
    (half_pos Moment.positive)
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [hh,hl,c.log_one] with n hn he h₁
  have he' := (abs_le.mp he).1
  unfold errorSeq discrepancy at he'
  unfold loss power
  linarith only [hn,he',le_mul_of_one_le_right (mul_nonneg hL (sq_nonneg (t n))) h₁]

theorem reference_loss (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (b : Inner.Base (refs e) t ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      loss (refs e n) (t n) ρ - leading (refs e n) (t n) ≤ K*(t n)^2*scaleLog (t n) := by
  have hp := (offset_pos hρ).le
  have ht := trace_reference c hρ
  obtain ⟨a,ha,hf⟩ := b.floor
  obtain ⟨K,hK,hh⟩ := Moment.reference_along c hρ hp ha hf
  obtain ⟨L,hL,hl⟩ := error_bound c hρ hp b ht.control ht.tolerance_limit zero_lt_one
  refine ⟨2*K+L,by positivity,?_⟩
  filter_upwards [hh,hl,c.log_one] with n hn he h₁
  have he' := (abs_le.mp he).2
  unfold errorSeq discrepancy at he'
  unfold loss power
  change sphericalPower (refs e n) - luminosity (actual (refs e n) (t n) ρ) -
    inner ρ (offset ρ) (t n) (refs e n) ≤ L*(t n)^2+1*t n*momentSeq (refs e) t ρ (offset ρ) n at he'
  linarith only [(abs_le.mp hn.2).2,he',mul_le_mul_of_nonneg_left hn.1 (scale_pos c.scale n).le,
    le_mul_of_one_le_right (mul_nonneg hL (sq_nonneg (t n))) h₁]

theorem retained (c : CoreLimit e t) (hρ : 60 ≤ ρ) (ht : Trace e t ρ)
    (b : Inner.Base e t ρ) (f : Inner.Base (refs e) t ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      Moment.price/2*t n*momentSeq e t ρ (offset ρ) n + leading (e n) (t n) -
        leading (reference (e n).τ) (t n) ≤ lossChange (e n) (t n) ρ +
          K*(t n)^2*scaleLog (t n) + penalty/2*t n*excessPos (e n) ρ := by
  obtain ⟨K,hK,hh⟩ := actual_loss c hρ ht b (half_pos penalty_pos)
  obtain ⟨L,hL,hl⟩ := reference_loss c hρ f
  refine ⟨K+L,by positivity,?_⟩
  filter_upwards [hh,hl] with n hn he
  unfold refs at he
  unfold lossChange
  linarith only [hn,he]

end HawkingRadiation.FixedWall
