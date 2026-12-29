import HawkingRadiation.BinetAbel
import HawkingRadiation.FiniteLog

/-! The exact logarithmic subtraction for the Abel transform. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped Topology

lemma unit_thermal_first : (∫ t in Ioi 0, t/(exp t-1)) = π^2/6 := by
  have he := integral_comp_mul_left_Ioi' (fun t => t/(exp t-1)) 0
    (by positivity : 0 < 2*π)
  rw [mul_zero, smul_eq_mul] at he
  have h (x : ℝ) : 2*π*x/(exp (2*π*x)-1) = 2*π*(x*occupation x) := by
    unfold occupation
    ring
  simp_rw [h, integral_const_mul, planck_first] at he
  rw [← he]
  ring

lemma unit_thermal_int : IntegrableOn (fun t => t/(exp t-1)) (Ioi 0) := by
  by_contra hn
  have he := unit_thermal_first
  rw [integral_undef hn] at he
  exact (by positivity : 0 < π^2/6).ne he

lemma damping_le {ε t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    |1-exp (-ε*t)| ≤ ε*t := by
  have hp := exp_le_one_iff.mpr (by nlinarith : -ε*t ≤ 0)
  rw [abs_of_nonneg (sub_nonneg.mpr hp)]
  linarith [add_one_le_exp (-ε*t)]

lemma euler_kernel_int {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => 1/(exp t-1) - exp (-ε*t)/t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).add
    (unit_thermal_int.const_mul ε)).mono' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 < t := ht
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr ht')
  have hh : |1/(exp t-1)-1/t| ≤ 1 := by
    have := binetRemainder_bound ht'
    unfold binetRemainder at this
    rw [abs_le] at this ⊢
    constructor <;> linarith
  rw [Real.norm_eq_abs, show 1/(exp t-1) - exp (-ε*t)/t =
    exp (-ε*t)*(1/(exp t-1)-1/t)+(1-exp (-ε*t))/(exp t-1) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq (mul_one _)
  · dsimp only
    rw [abs_div, abs_of_pos hp, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (damping_le hε ht') hp.le

private def primitive (ε t : ℝ) :=
  log (1-exp (-t)) - exp (-ε*t)*log t

private lemma primitive_zero (ε : ℝ) :
    ContinuousWithinAt (primitive ε) (Ici 0) 0 := by
  have he (r : ℝ) : Tendsto (fun t : ℝ => (1-exp (-r*t))/t) (𝓝[>] 0) (𝓝 r) := by
    have hd : HasDerivAt (fun t : ℝ => 1-exp (-r*t)) r 0 := by
      simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-r)).exp.const_sub 1)
    simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using
      hd.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  have h₁ := (he 1).log one_ne_zero
  have h₂ := (he ε).mul (tendsto_log_mul_rpow_nhdsGT_zero (by positivity : (0:ℝ)<1))
  simp only [neg_mul, one_mul, log_one] at h₁
  simp only [rpow_one, mul_zero] at h₂
  rw [← continuousWithinAt_Ioi_iff_Ici, ContinuousWithinAt, show primitive ε 0 = 0 by
    simp [primitive]]
  refine (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa only [add_zero] using h₁.add h₂).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hp : 0 < t := ht
  have hd := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  unfold primitive
  rw [log_div hd.ne' hp.ne']
  field_simp
  ring

private lemma primitive_infty {ε : ℝ} (hε : 0 < ε) :
    Tendsto (primitive ε) atTop (𝓝 0) := by
  have h₁ := ((tendsto_const_nhds (x := (1:ℝ))).sub tendsto_exp_neg_atTop_nhds_zero).log
    (by norm_num)
  have h₂ := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 ε hε
  simp only [sub_zero, log_one] at h₁
  simp only [rpow_one] at h₂
  have h₃ : Tendsto (fun t => exp (-ε*t)*log t) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₂ ?_ ?_
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
      exact mul_nonneg (exp_pos _).le (log_nonneg ht)
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
      exact (mul_le_mul_of_nonneg_left (log_le_self ht) (exp_pos _).le).trans_eq (mul_comm _ _)
  unfold primitive
  simpa only [sub_zero] using h₁.sub h₃

private lemma scaled_log {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t => log (ε*t)*exp (-(ε*t))) (Ioi 0) ∧
    ε * (∫ t in Ioi 0, log (ε*t)*exp (-(ε*t))) = -eulerMascheroniConstant := by
  have he := integral_comp_mul_left_Ioi' (fun t => log t*exp (-t)) 0 hε
  rw [smul_eq_mul, mul_zero, ← neg_neg (∫ t in Ioi 0, log t*exp (-t)),
    ← eulerMascheroniConstant_eq_neg_integral_log] at he
  refine ⟨?_, he⟩
  by_contra hn
  rw [integral_undef hn] at he
  linarith [one_half_lt_eulerMascheroniConstant]

theorem euler_kernel {ε : ℝ} (hε : 0 < ε) :
    (∫ t in Ioi 0, 1/(exp t-1) - exp (-ε*t)/t) = eulerMascheroniConstant + log ε := by
  have hi := (scaled_log hε).1.sub
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul (log ε))
  let G (t : ℝ) := log (ε*t)*exp (-(ε*t)) - log ε*exp (-ε*t)
  change IntegrableOn G (Ioi 0) at hi
  have hd (t : ℝ) (ht : t ∈ Ioi (0:ℝ)) : HasDerivAt (primitive ε)
      ((1/(exp t-1)-exp (-ε*t)/t)+ε*G t) t := by
    have ht' : 0 < t := ht
    have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht'))
    have hx := ((hasDerivAt_id' t).neg.exp.const_sub (1:ℝ)).log hp.ne'
    have hy := ((hasDerivAt_id' t).const_mul (-ε)).exp.mul (hasDerivAt_log ht'.ne')
    convert hx.sub hy using 1
    · rfl
    dsimp only [Pi.neg_apply, G]
    rw [log_mul hε.ne' ht'.ne', ← neg_mul, exp_neg t]
    have hn := sub_pos.mpr (one_lt_exp_iff.mpr ht')
    field_simp
    ring
  have he := integral_Ioi_of_hasDerivAt_of_tendsto (primitive_zero ε) hd
    ((euler_kernel_int hε).add (hi.const_mul ε)) (primitive_infty hε)
  rw [integral_add (euler_kernel_int hε) (hi.const_mul ε)] at he
  simp only [G, integral_const_mul, integral_sub (scaled_log hε).1
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).const_mul (log ε)),
    integral_exp_mul_Ioi (neg_lt_zero.mpr hε), primitive, mul_zero, neg_zero,
    exp_zero, sub_self, log_zero] at he
  rw [mul_sub ε, (scaled_log hε).2, show ε * (log ε * (-1 / -ε)) = log ε by field_simp] at he
  linarith

end HawkingRadiation.Finite
