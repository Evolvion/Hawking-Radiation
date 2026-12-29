import HawkingRadiation.MomentClose

/-! # The common optical profile on both sides of the comparison -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.FixedWall
open Density HawkingRadiation.Inner

open HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {ρ π₀ : ℝ} {t : ℕ → ℝ}

theorem actual_sharp (h : Competitor sphericalPower e) (hρ : 60 ≤ ρ) :
    Sharp e (horizonScale ∘ e)
      (startSeq ρ (offset ρ) e (horizonScale ∘ e))
      (paths ρ (offset ρ) e (horizonScale ∘ e)) := by
  have hc := coarse hρ h.core ((trace_actual h hρ).window.mono fun _ hn => hn.mass)
    (preliminary h hρ).1
  exact h.bootstrap hρ (offset_pos hρ).le hc
    (leading_difference hρ h.core (h.core.cut_rate h hc)
      (Lower.of_tendsto (leading_residual h hρ)))

theorem ref_time (c : CoreLimit e t) :
    (horizonScale ∘ refs e) =ᶠ[atTop] t := by
  filter_upwards [(cold_scale c.cold c.scale).eventually reference_temperature] with n hn
  change (reference (e n).τ).τ / (4*π) = _
  rw [hn,c.scale]
  field_simp

theorem ref_sharp (c : CoreLimit e t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀) :
    Sharp (refs e) (horizonScale ∘ refs e) (startSeq ρ π₀ (refs e) t)
      (paths ρ π₀ (refs e) t) := by
  have ht := cold_scale c.cold c.scale
  have hf := ht.eventually (reference_floor hρ)
  have hc := ref_optimal c
  have hr := (hc.1.rigidity hc.2).1
  have hs : ∀ᶠ n in atTop, (refs e n).τ = 4*π*t n :=
    (ht.eventually reference_temperature).mono fun n hn => hn.trans (c.scale n)
  have h₀ := path_limit (f:=refs e) c hρ hπ hs floorValue_pos hf
  have ha := alpha_reference.comp ht
  refine ⟨hr,?_,?_,?_,?_⟩
  · filter_upwards [h₀,ref_time c] with n hn hu
    rw [hu]
    exact hn
  · have hu := c.cold.const_mul (|π₀|+ρ/floorValue)
    rw [mul_zero] at hu
    refine tendsto_const_nhds.squeeze' hu (h₀.mono fun _ hn => hn.start.1.le) ?_
    filter_upwards [hf] with n hn using Moment.start_cap (scale_pos c.scale n) floorValue_pos hρ hn
  · have hu := (c.cold.const_mul 100).div ha AStar_pos.ne'
    rw [mul_zero,zero_div] at hu
    refine tendsto_const_nhds.squeeze' hu (.of_forall fun _ =>
      (y_pos _ (by norm_num : (1:ℝ) < 101/100)).le) ?_
    filter_upwards [hs,ht.eventually rn_reference] with n hn hR using (hR.start hn).2
  obtain ⟨K,hK,hh⟩ := Moment.reference_along c hρ hπ floorValue_pos hf
  have hl := (((tendsto_const_nhds (x:=12*π-2*Support.seriesMoment)).div
    ha AStar_pos.ne').neg).sub ((scaled_log c).const_mul K)
  rw [mul_zero,sub_zero] at hl
  apply (Lower.of_tendsto hl).mono
  filter_upwards [hh,ref_time c] with n hn he
  rw [he,scaled]
  have hv := (abs_le.mp hn.2).2
  have ht' := scale_pos c.scale n
  unfold Density.inner full leading at hv
  have hg := Moment.radial_nonneg ρ (t n) (harmonic ρ π₀ (refs e n))
  change -((12*π-2*Support.seriesMoment)/alpha (refs e n)) - K*(t n*scaleLog (t n)) ≤ _
  rw [le_neg,div_le_iff₀ ht']
  simp only [neg_sub,sub_mul,neg_mul,div_mul_eq_mul_div,startSeq,paths]
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv,hg]

end HawkingRadiation.FixedWall
