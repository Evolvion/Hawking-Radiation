import HawkingRadiation.SignSlowReflection

/-! # The endpoint response at small thermal frequencies -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Transfer Real HawkingRadiation.Uniform

variable {k r : ℝ}

theorem weight_quadratic (hk : 0 < k) : weight k ≤ k^2/5 := by
  have h₀ : 75 ≤ π^4 :=
    le_trans (by norm_num : (75:ℝ) ≤ 3^4) (pow_le_pow_left₀ (by norm_num) pi_gt_three.le 4)
  have he : Spectrum.p k ≤ k^2 := by
    rw [Spectrum.p,div_le_iff₀ (Spectrum.exp_sub_one_pos hk)]
    linarith only [mul_le_mul_of_nonneg_left (add_one_le_exp k) (sq_nonneg k)]
  rw [weight,div_le_iff₀ (by positivity)]
  linarith only [he,mul_le_mul_of_nonneg_right h₀ (sq_nonneg k)]

theorem reflected_envelope_mul (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : 1 < r) :
    |tangent r| * (scale*k) * reflection k r ≤ envelope r/10 := by
  have ht := scale_pos
  have hx := zero_lt_one.trans hr
  have hh := reflected_envelope hk hw hr
  have he : 0 ≤ envelope r := by
    exact add_nonneg (spike_pos hr).le (mul_nonneg (by norm_num) (decay_pos hx).le)
  have hs := sqrt_pos.mpr hx
  have hz : √(scale*k) ≤ 1/100 := sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩
  rw [show k*(scale*r)=scale*k*r by ring,sqrt_mul (mul_pos ht hk).le,
    ← mul_assoc,← mul_assoc,mul_div_cancel_right₀ _ hs.ne'] at hh
  have hf := mul_le_mul hh hz (sqrt_nonneg _) (by positivity)
  rw [mul_assoc, ← sq, sq_sqrt (mul_pos ht hk).le] at hf
  linarith

theorem response_small (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : 1 < r) :
    |(baseModes 1).atCut (baseModes 1) k (scale*r)| ≤ 4*k*45*reflection k r := by
  let c := correction (outerRatio (outer k) (scale*r)) (innerRatio (inner k) (scale*r))
  have hi : Incoming (inner k) := (baseModes 1).inc hk
  have ho : Outgoing (outer k) := (baseModes 1).out hk
  have hm : |(Complex.I*c).re| ≤ reflection k r := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_I,one_mul]
    exact le_rfl
  have hl := low_W_lower hk hw
  have hd : 1/‖W k‖^2 ≤ 45 := by
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (3/20)^2)
      (pow_le_pow_left₀ (by norm_num) hl 2)).trans (by norm_num)
  change |response (outer k) (inner k) (scale*r)| ≤ _
  rw [response,kernel,← value_ratio ho hi scale_pos hk (onExterior hr),value_eq scale_pos hk,
    (outer k).D_eq (inner k) scale_pos hk,← W_eq k hr,
    Complex.normSq_eq_norm_sq,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*k*(1/‖W k‖^2))]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hd (by positivity)) hm (abs_nonneg _) (by positivity)

theorem integrand_low (hk : 0 < k) (hw : scale*k ≤ 1/10000) (hr : 1 < r) :
    ‖integrand k r‖ ≤ (18/5*k^2)*envelope r := by
  have ht := scale_pos
  have hp := weight_pos hk
  rw [integrand,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos ht,abs_of_pos hp]
  have hb := response_small hk hw hr
  have hf := reflection_nonneg k r
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb ht.le)
    (abs_nonneg _)) (weight_quadratic hk) hp.le (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right (reflected_envelope_mul hk hw hr) (sq_nonneg k)]

theorem spectral_low (hk : 0 < k) (hw : scale*k ≤ 1/10000) :
    ‖spectral k‖ ≤ 40*k^2 := by
  refine (norm_integral_le_of_norm_le
    (envelope_integrable.const_mul (18/5*k^2)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using integrand_low hk hw hr
  rw [integral_const_mul,envelope_integral]
  linarith only [sq_nonneg k]

end HawkingRadiation.Response.Endpoint
