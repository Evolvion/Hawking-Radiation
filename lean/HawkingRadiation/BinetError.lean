import HawkingRadiation.BinetEuler

/-! Frullani term and a uniform integrable error estimate for passage to the
imaginary axis in Binet's formula. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped Topology

private lemma sine_parameter {a t : ℝ} (ha : 0 < a) (ht : 0 < t) :
    (∫ s in Ioc 0 a, sin (s*t)) = (1-cos (a*t))/t := by
  have hd (s : ℝ) (_ : s ∈ uIcc 0 a) :
      HasDerivAt (fun x => -cos (x*t)/t) (sin (s*t)) s := by
    convert (((hasDerivAt_id' s).mul_const t).cos.neg.div_const t) using 1
    field_simp
  have hi : Continuous (fun s => sin (s*t)) := by fun_prop
  rw [← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _),
    zero_mul, cos_zero]
  ring

private lemma rational_parameter {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    (∫ s in Ioc 0 a, s/(ε^2+s^2)) = log (ε^2+a^2)/2-log ε := by
  have hd (s : ℝ) (_ : s ∈ uIcc 0 a) :
      HasDerivAt (fun x => log (ε^2+x^2)/2) (s/(ε^2+s^2)) s := by
    have hh := ((((hasDerivAt_id' s).pow 2).const_add (ε^2)).log (show ε^2+s^2 ≠ 0 by positivity)).div_const 2
    convert hh using 1
    norm_num
    ring
  have hi : Continuous (fun s => s/(ε^2+s^2)) := by
    exact continuous_id.div (by fun_prop) (fun _ => by positivity)
  rw [← intervalIntegral.integral_of_le ha.le,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable _ _)]
  norm_num [log_pow]

theorem cosine_frullani {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    IntegrableOn (fun t => exp (-ε*t)*((1-cos (a*t))/t)) (Ioi 0) ∧
    (∫ t in Ioi 0, exp (-ε*t)*((1-cos (a*t))/t)) = log (ε^2+a^2)/2-log ε := by
  let F (t s : ℝ) := exp (-ε*t)*sin (s*t)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 a))) := by
    have hc : IntegrableOn (fun _ : ℝ => (1:ℝ)) (Ioc 0 a) := integrableOn_const
      (measure_Ioc_lt_top.ne)
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mul_prod hc).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry F; fun_prop)) ?_
    filter_upwards with p
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left (abs_sin_le_one _) (exp_pos _).le
  have hh : (fun t => ∫ s in Ioc 0 a, F t s) =ᵐ[volume.restrict (Ioi 0)]
      fun t => exp (-ε*t)*((1-cos (a*t))/t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold F
    rw [integral_const_mul, sine_parameter ha ht]
  refine ⟨hi.integral_prod_left.congr hh, ?_⟩
  rw [← integral_congr_ae hh, integral_integral_swap hi]
  unfold F
  simp_rw [(laplace_cis _ _ hε).1, rational_parameter hε ha]

private def remainder (ε a t : ℝ) :=
  cos (a*t)*(1-exp (-ε*t))/(exp t-1)

private lemma remainder_bound {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    IntegrableOn (remainder ε a) (Ioi 0) ∧
    |∫ t in Ioi 0, remainder ε a t| ≤ ε*(π^2/6) := by
  have hh : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖remainder ε a t‖ ≤ ε*(t/(exp t-1)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hp := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < t from ht))
    unfold remainder
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hp, abs_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right ((mul_le_mul (abs_cos_le_one _) (damping_le hε ht)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)) hp.le
  refine ⟨(unit_thermal_int.const_mul ε).mono'
    (Measurable.aestronglyMeasurable (by unfold remainder; fun_prop)) hh, ?_⟩
  have he := norm_integral_le_of_norm_le (unit_thermal_int.const_mul ε) hh
  rwa [Real.norm_eq_abs, integral_const_mul, unit_thermal_first] at he

private lemma correction {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    cosineSeries a - (log a + eulerMascheroniConstant) - abelBinet ε a =
      (log (ε^2+a^2)/2-log a) + ε/(ε^2+a^2)/2 - ∫ t in Ioi 0, remainder ε a t := by
  have hi : IntegrableOn (fun t => exp (-ε*t)*cos (a*t)) (Ioi 0) := by
    by_contra hn
    have he := (laplace_cis a ε hε).2
    rw [integral_undef hn] at he
    exact (by positivity : 0 < ε/(ε^2+a^2)).ne he
  have he (t : ℝ) : -(exp (-ε*t)*cos (a*t)*binetRemainder t) =
       (1-cos (a*t))/(exp t-1) - (1/(exp t-1)-exp (-ε*t)/t) -
       exp (-ε*t)*((1-cos (a*t))/t) + remainder ε a t -
       (exp (-ε*t)*cos (a*t))*(1/2) := by
    unfold binetRemainder remainder
    ring
  have h₁ := (cosine_integrable a).sub (euler_kernel_int hε)
  have h₂ := h₁.sub (cosine_frullani hε ha).1
  have h₃ := h₂.add (remainder_bound hε a).1
  unfold abelBinet
  rw [← integral_neg]
  simp_rw [he]
  have hs := integral_sub h₃ (hi.mul_const (1/2:ℝ))
  have ht := integral_add h₂ (remainder_bound hε a).1
  have hu := integral_sub h₁ (cosine_frullani hε ha).1
  simp only [Pi.sub_apply, Pi.add_apply] at hs ht hu
  rw [hs, ht, hu, integral_sub (cosine_integrable a) (euler_kernel_int hε),
    cosine_transform, euler_kernel hε, (cosine_frullani hε ha).2, integral_mul_const,
    (laplace_cis _ _ hε).2]
  ring

/-- Error controlled by the third and fifth moments after thermal weighting. -/
theorem abelBinet_error {ε a : ℝ} (hε : 0 < ε) (h₁ : ε ≤ 1) (ha : 0 < a) :
    |cosineSeries a - (log a + eulerMascheroniConstant) - abelBinet ε a| ≤
      ε*(1/a^2 + π^2/6) := by
  have hlog : |log (ε^2+a^2)/2-log a| ≤ ε/a^2/2 := by
    have hh : log (ε^2+a^2)/2-log a = log ((ε^2+a^2)/a^2)/2 := by
      rw [log_div (by positivity) (by positivity), log_pow]
      push_cast
      ring
    have hp : 1 ≤ (ε^2+a^2)/a^2 := by rw [le_div_iff₀ (by positivity)]; nlinarith
    rw [hh, abs_of_nonneg (div_nonneg (log_nonneg hp) (by norm_num))]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    refine (log_le_sub_one_of_pos (by positivity)).trans ?_
    field_simp
    nlinarith
  have hr : |ε/(ε^2+a^2)/2| ≤ ε/a^2/2 := by
    rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_left hε.le (by positivity) (by nlinarith)) (by norm_num)
  rw [correction hε ha]
  refine (abs_sub _ _).trans ((add_le_add
    ((abs_add_le _ _).trans (add_le_add hlog hr)) (remainder_bound hε a).2).trans_eq ?_)
  ring

end HawkingRadiation.Finite
