import HawkingRadiation.FiniteLinear

/-! The finite part of the inner quadratic tail in the rescaled variable v=τs. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped Topology


private lemma deriv_log_throat {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => log (1-exp (-x))) (1/(exp t-1)) t := by
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  have hd := (((hasDerivAt_id' t).neg.exp).const_sub 1).log hp.ne'
  convert hd using 1
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  dsimp only [Pi.neg_apply]
  rw [exp_neg]
  field_simp

private lemma tendsto_log_throat :
    Tendsto (fun x => log (1-exp (-x))) atTop (𝓝 0) := by
  simpa using (tendsto_exp_neg_atTop_nhds_zero.const_sub 1).log (by norm_num)

private lemma sin_decay (a : ℝ) :
    Tendsto (fun t => sin (a*t)/(exp t-1)) atTop (𝓝 0) := by
  have ht : Tendsto (fun t => exp t - 1) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (b+1))] with x hx
    linarith
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop 1)
  filter_upwards [eventually_gt_atTop 0] with t ht
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hh]
  exact div_le_div_of_nonneg_right (abs_sin_le_one _) hh.le

private lemma sine_sq_integrable (a : ℝ) {τ : ℝ} (ht : 0 < τ) :
    IntegrableOn (fun x => sin (a*x)/(exp x-1)^2) (Ioi τ) := by
  have hs := ((sine_integrable a).mono_set (Ioi_subset_Ioi ht.le)).norm
  refine (hs.const_mul (1/(exp τ-1))).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t hh
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have he : exp τ-1 ≤ exp t-1 := by
    linarith [exp_le_exp.mpr (show τ ≤ t from le_of_lt hh)]
  have h₃ := h₁.trans_le he
  rw [show sin (a*t)/(exp t-1)^2 = 1/(exp t-1)*(sin (a*t)/(exp t-1)) by field_simp,
      norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 1/(exp t-1))]
  exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le h₁ he) (norm_nonneg _)

private lemma deriv_sine {x : ℝ} (hx : 0 < x) (a : ℝ) :
    HasDerivAt (fun t => sin (a*t)/(exp t-1))
      (a*(1/(exp x-1)) - a*((1-cos (a*x))/(exp x-1))
       - sin (a*x)/(exp x-1) - sin (a*x)/(exp x-1)^2) x := by
  have hn := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have hh := (((hasDerivAt_id' x).const_mul a).sin).div
    ((hasDerivAt_exp x).sub_const 1) hn.ne'
  convert hh using 1
  field_simp
  ring

theorem inner_tail_identity (a : ℝ) {τ : ℝ} (ht : 0 < τ) :
    (∫ x in Ioi τ, sin (a*x)/(exp x-1)^2) =
      sin (a*τ)/(exp τ-1) - a*log (1-exp (-τ))
      - a*(∫ x in Ioi τ, (1-cos (a*x))/(exp x-1))
      - (∫ x in Ioi τ, sin (a*x)/(exp x-1)) := by
  have hd : ∀ x ∈ Ici τ, HasDerivAt (fun y => log (1-exp (-y))) (1/(exp x-1)) x :=
    fun _ hx => deriv_log_throat (ht.trans_le hx)
  have hp : ∀ x ∈ Ioi τ, 0 ≤ 1/(exp x-1) :=
    fun _ hx => one_div_nonneg.mpr (sub_nonneg.mpr (one_le_exp_iff.mpr (ht.trans hx).le))
  have hlog := integral_Ioi_of_hasDerivAt_of_nonneg' hd hp tendsto_log_throat
  have h₁ := (integrableOn_Ioi_deriv_of_nonneg' hd hp tendsto_log_throat).const_mul a
  have h₂ := ((cosine_integrable a).mono_set (Ioi_subset_Ioi ht.le)).const_mul a
  have h₃ := (sine_integrable a).mono_set (Ioi_subset_Ioi ht.le)
  have h₄ := sine_sq_integrable a ht
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => deriv_sine (ht.trans_le hx) a) (((h₁.sub h₂).sub h₃).sub h₄) (sin_decay a)
  erw [integral_sub ((h₁.sub h₂).sub h₃) h₄, integral_sub (h₁.sub h₂) h₃,
       integral_sub h₁ h₂, integral_const_mul a, hlog, integral_const_mul a] at h
  linarith


private lemma slope_zero (f : ℝ → ℝ) :
    slope f 0 = fun x => (f x - f 0)/x := by
  ext x
  rw [slope_def_field, sub_zero]

private lemma sine_boundary (a : ℝ) :
    Tendsto (fun τ => sin (a*τ)/(exp τ-1)) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have ht := ((hasDerivAt_id' (0:ℝ)).const_mul a).sin
  have hs : Tendsto (fun τ => sin (a*τ)/τ) (𝓝[>] (0:ℝ)) (𝓝 a) := by
    simpa [slope_zero] using (hasDerivAt_iff_tendsto_slope_left_right.mp ht).2
  have he : Tendsto (fun τ => (exp τ-1)/τ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [slope_zero] using
      (hasDerivAt_iff_tendsto_slope_left_right.mp (hasDerivAt_exp 0)).2
  have h := hs.div he one_ne_zero
  rw [div_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact div_div_div_cancel_right₀ (show τ ≠ 0 from (show 0 < τ from hτ).ne') _ _

private lemma log_boundary :
    Tendsto (fun τ => log (1-exp (-τ)) + log (1/τ)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hd := ((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1
  have hx : Tendsto (fun τ => (1-exp (-τ))/τ) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    simpa [slope_zero] using (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have h := hx.log one_ne_zero
  rw [log_one] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  have ht : 0 < τ := hτ
  have hn := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  rw [log_div hn.ne' ht.ne', log_div one_ne_zero ht.ne', log_one]
  ring

/-- After subtracting a log(1/τ), the complete constant in the inner
quadratic tail. The frequency ratio a is fixed and strictly positive. -/
theorem tendsto_inner_tail {a : ℝ} (ha : 0 < a) :
    Tendsto (fun τ => (∫ x in Ioi τ, sin (a*x)/(exp x-1)^2) - a*log (1/τ))
      (𝓝[>] (0:ℝ)) (𝓝 (a*(1-cosineSeries a)-sineFactor a)) := by
  have hc := ((cosine_integrable a).continuousWithinAt_Ici_primitive_Ioi.mono
    Ioi_subset_Ici_self).tendsto
  have hs := ((sine_integrable a).continuousWithinAt_Ici_primitive_Ioi.mono
    Ioi_subset_Ici_self).tendsto
  have ht := (((sine_boundary a).sub (log_boundary.const_mul a)).sub
    (hc.const_mul a)).sub hs
  rw [cosine_transform, sine_transform ha,
    show a-a*0-a*cosineSeries a = a*(1-cosineSeries a) by ring] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [inner_tail_identity a hτ]
  ring

end HawkingRadiation.Finite
