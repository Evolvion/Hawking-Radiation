import HawkingRadiation.HarmonicSeries

/-! # Absolute convergence of the two-ended radial moment -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open HawkingRadiation.Finite Series

theorem integrable_decay {f : ℝ → ℝ} {a p C : ℝ} (ha : 0 < a) (hp : p < -1)
    (hc : ContinuousOn f (Ici a))
    (h : ∀ᶠ x in atTop, |f x| ≤ C*x^p) : IntegrableOn f (Ioi a) := by
  obtain ⟨b,hb⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop a))
  have hl := (hb b le_rfl).2
  rw [← Ioc_union_Ioi_eq_Ioi hl]
  refine ((hc.mono Icc_subset_Ici_self).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).union ?_
  have hi := (integrableOn_Ioi_rpow_of_lt hp (ha.trans_le hl)).const_mul C
  apply hi.mono' ((hc.mono (Ioi_subset_Ici hl)).aestronglyMeasurable measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact (hb x (le_of_lt hx)).1

theorem integrable_squared {f : ℝ → ℝ} {a b : ℝ} (ha : 0 < a)
    (hc : ContinuousOn f (Ici a))
    (h : Tendsto (fun s => s^2*f s) atTop (𝓝 b)) : IntegrableOn f (Ioi a) := by
  refine integrable_decay (C:=|b|+1) ha (by norm_num : (-2:ℝ) < -1) hc ?_
  filter_upwards [h.abs.eventually_lt_const (show |b| < |b|+1 by linarith),
    eventually_gt_atTop 0] with x hx hp
  rw [abs_mul,abs_of_pos (sq_pos_of_pos hp)] at hx
  rw [rpow_neg hp.le,rpow_two,← div_eq_mul_inv,le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
  exact hx.le

def radialRemainder := Finite.residual plusProfile minusProfile muStar AStar bStar 0

theorem remainder_cont {s : ℝ} (hs : 0 < s) : ContinuousAt radialRemainder s := by
  have hp := plus_cont hs
  have hm := minus_cont hs
  unfold radialRemainder Finite.residual
  fun_prop (disch := positivity)

theorem integrable_radialRemainder : IntegrableOn radialRemainder (Ioi 1) := by
  have hh := Series.outer.fourth.add Series.inner.fourth
  refine integrable_squared (b:=_) zero_lt_one
    (fun s hs => (remainder_cont (zero_lt_one.trans_le hs)).continuousWithinAt) (hh.congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with x hx
  have ha := AStar_pos
  simp only [nextTerm,radialRemainder,Finite.residual,plusProfile,minusProfile,outerRadius,
    cPlus,cMinus,bPlus,bMinus]
  field_simp
  ring

theorem moment_limit :
    Tendsto (fun s => ∫ x in (1:ℝ)..s, radialRemainder x) atTop (𝓝 harmonicMoment) :=
  intervalIntegral_tendsto_integral_Ioi 1 integrable_radialRemainder tendsto_id

end HawkingRadiation.ReferenceWave
