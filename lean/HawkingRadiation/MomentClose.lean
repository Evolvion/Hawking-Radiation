import HawkingRadiation.MomentEarly

/-! # Closing the rate estimate with the geometric support inequality -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open Density HawkingRadiation.Inner

open HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ}

private theorem lower_cost (c : CoreLimit e t) (hρ : 60 ≤ ρ) (ht : Trace e t ρ)
    (h : Competitor sphericalPower e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      lossChange (e n) (t n) ρ + penalty*t n*excessPos (e n) ρ ≤
        leading (e n) (t n) - leading (reference (e n).τ) (t n) +
          B*(t n)^2*scaleLog (t n) := by
  obtain ⟨B,hB,hh⟩ := shift_coarse hρ c (ht.window.mono fun _ hn => hn.mass)
  refine ⟨B+1,by positivity,?_⟩
  filter_upwards [hh,c.log_one,c.support hρ (-1) (by norm_num)] with n hn hl hs
  have hp := scale_pos c.scale n
  rw [lt_div_iff₀ hp] at hs
  have hv := mul_lt_mul_of_pos_left hs hp
  have ht' := mul_nonneg (mul_pos hp penalty_pos).le (sq_nonneg (alpha (e n)-AStar))
  have hg := le_mul_of_one_le_right (sq_nonneg (t n)) hl
  unfold shift at hn
  unfold lossChange loss leading
  unfold atCut cost at hv
  simp only [mul_add,mul_sub,← mul_div_assoc] at hv ⊢
  linarith only [hv,ht',hg,hn,h.cheaper n]

theorem combined (c : CoreLimit e t) (hρ : 60 ≤ ρ) (ht : Trace e t ρ)
    (h : Competitor sphericalPower e) (b : Inner.Base e t ρ) (f : Inner.Base (refs e) t ρ) :
    early e t ρ ∧
      ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, momentSeq e t ρ (offset ρ) n ≤ K*t n*scaleLog (t n) := by
  obtain ⟨B,hB,hb⟩ := lower_cost c hρ ht h
  obtain ⟨K,hK,hk⟩ := retained c hρ ht b f
  obtain ⟨L,_,hs⟩ := ht.control.samples c b hρ (offset_pos hρ).le
  have hp := Moment.positive
  constructor
  · refine ⟨2*K+B,by positivity,?_⟩
    filter_upwards [hb,hk,hs] with n hn he hf
    have hu : 0 ≤ Moment.price*t n*momentSeq e t ρ (offset ρ) n :=
      mul_nonneg (mul_pos hp hf.core.pos).le hf.linear_nonneg
    linarith only [hn,he,hu]
  refine ⟨2*(K+B)/Moment.price,by positivity,?_⟩
  filter_upwards [hb,hk] with n hn he
  have hu := scale_pos c.scale n
  have hv := mul_nonneg (mul_pos penalty_pos hu).le
    (show 0 ≤ excessPos (e n) ρ from le_max_right _ _)
  apply le_of_mul_le_mul_left _ hu
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_div_assoc,le_div_iff₀ hp]
  linarith only [hv,hn,he]

theorem preliminary (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    early e (horizonScale ∘ e) ρ ∧ ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      momentSeq e (horizonScale ∘ e) ρ (offset ρ) n ≤
        K*horizonScale (e n)*scaleLog (horizonScale (e n)) :=
  combined h.core hρ (trace_actual h hρ) h (base h hρ) (base_ref h hρ)

theorem ref_moment (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      momentSeq (refs e) (horizonScale ∘ e) ρ (offset ρ) n ≤
        K*horizonScale (e n)*scaleLog (horizonScale (e n)) := by
  obtain ⟨a,ha,hf⟩ := (base_ref h hρ).floor
  obtain ⟨K,hK,hh⟩ := Moment.reference_along h.core hρ (offset_pos hρ).le ha hf
  exact ⟨K,hK,hh.mono fun _ hn => hn.1⟩

end HawkingRadiation.FixedWall
