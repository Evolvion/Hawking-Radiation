import HawkingRadiation.HotLog
import HawkingRadiation.HotEndpoints
import HawkingRadiation.RetainedLoss
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! The high-temperature argument from the unweighted transmission log budget.
All integrals below are with respect to the original scaled frequency k. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

/-- Weight after cancelling k² against the scalar normalization. -/
def f₀ (k : ℝ) := k/(exp k-1)

def boltzmann (k : ℝ) := k * exp (-k)

def lowGain (y k : ℝ) :=
  boltzmann y * ((1+y-log y) + log k - k + logPlanck k)

/-- Actual s-wave spectral factor in thermal units. -/
def scalar (τ : ℝ) (G : ℝ → ℝ) (k : ℝ) := G k / (4*((τ/(4*π))*k)^2)

lemma f₀_pos {k : ℝ} (hk : 0 < k) : 0 < f₀ k :=
  div_pos hk (sub_pos.mpr (one_lt_exp_iff.mpr hk))

lemma integrable_f₀ : IntegrableOn f₀ (Ioi 0) := by
  have he := integral_comp_mul_left_Ioi' f₀ 0 (by positivity : 0 < 2*π)
  rw [mul_zero, smul_eq_mul] at he
  have hf (x : ℝ) : f₀ (2*π*x) = 2*π*(x*Finite.occupation x) := by
    unfold f₀ Finite.occupation
    ring
  simp_rw [hf, integral_const_mul, Finite.planck_first] at he
  by_contra hn
  rw [integral_undef hn] at he
  exact (by positivity : 0 < 2*π*(2*π*(1/24))).ne' he

lemma integrable_transmission {G : ℝ → ℝ} (hm : Measurable G)
    (hp : ∀ k > 0, G k ∈ Ioc 0 1) :
    IntegrableOn (fun k => f₀ k*G k) (Ioi 0) := by
  apply integrable_f₀.mono' (Measurable.aestronglyMeasurable (by unfold f₀; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (f₀_pos hk) (hp k hk).1)]
  exact mul_le_of_le_one_right (f₀_pos hk).le (hp k hk).2

lemma boltzmann_le {k : ℝ} (hk : 0 < k) : boltzmann k ≤ f₀ k := by
  unfold boltzmann f₀
  rw [exp_neg, ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left hk.le (sub_pos.mpr (one_lt_exp_iff.mpr hk))
    (sub_le_self _ zero_le_one)

lemma boltzmann_antitone {y k : ℝ} (hy : 1 ≤ y) (hk : y ≤ k) :
    boltzmann k ≤ boltzmann y := by
  have ht : k ≤ y*exp (k-y) := by
    have hc := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k-y)) (by linarith : 0 ≤ y)
    nlinarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hk)]
  unfold boltzmann
  calc
    k*exp (-k) ≤ y*exp (k-y)*exp (-k) := mul_le_mul_of_nonneg_right ht (exp_pos _).le
    _ = _ := by rw [mul_assoc, ← exp_add, show k-y + -k = -y by ring]

lemma log_f₀ {k : ℝ} (hk : 0 < k) : log (f₀ k) = log k - k + logPlanck k := by
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hk))
  have hh : exp k-1 = exp k*(1-exp (-k)) := by
    rw [exp_neg, mul_sub, mul_one, mul_inv_cancel₀ (exp_ne_zero _)]
  unfold f₀ logPlanck
  rw [hh, log_div hk.ne' (mul_pos (exp_pos _) he).ne', log_mul (exp_ne_zero _) he.ne',
    log_exp]
  ring

/-- Gibbs tangent inequality in a form that also works for Gaussian tests. -/
lemma log_tangent {x m : ℝ} (hx : 0 < x) (hm : 0 < m) :
    m*(1+log x-log m) ≤ x := by
  have hh := log_le_sub_one_of_pos (div_pos hx hm)
  rw [log_div hx.ne' hm.ne'] at hh
  rw [mul_comm, ← le_div_iff₀ hm]
  linarith

lemma low_tangent {G y k : ℝ} (hy : 0 < y) (hk : 0 < k) (hp : 0 < G) :
    lowGain y k ≤ f₀ k*G + boltzmann y*(-log G) := by
  have hb : 0 < boltzmann y := mul_pos hy (exp_pos _)
  have he := log_tangent (mul_pos (f₀_pos hk) hp) hb
  have hh : log (boltzmann y) = log y-y := by
    unfold boltzmann
    rw [log_mul hy.ne' (exp_ne_zero _), log_exp]
    ring
  rw [hh, log_mul (f₀_pos hk).ne' hp.ne', log_f₀ hk] at he
  unfold lowGain
  linarith

lemma high_tangent {G y k : ℝ} (hy : 1 ≤ y) (hk : y ≤ k) (hp : G ∈ Ioc 0 1) :
    boltzmann k ≤ f₀ k*G + boltzmann y*(-log G) := by
  have hk' : 0 < k := by linarith
  have h₁ := mul_le_mul_of_nonneg_right (boltzmann_le hk') (le_of_lt hp.1)
  have h₂ := mul_le_mul_of_nonneg_right (boltzmann_antitone hy hk)
    (neg_nonneg.mpr (log_nonpos (le_of_lt hp.1) hp.2))
  have h₃ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (show 0 < G from hp.1))
    (show 0 ≤ boltzmann k from (mul_pos hk' (exp_pos _)).le)
  linarith


lemma lowGain_integrable {y : ℝ} (hy : 0 ≤ y) : IntegrableOn (lowGain y) (Ioc 0 y) := by
  have hc : IntegrableOn (fun _ => 1+y-log y) (Ioc 0 y) :=
    continuous_const.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hl : IntegrableOn log (Ioc 0 y) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mp intervalIntegral.intervalIntegrable_log'
  have hk : IntegrableOn (fun k : ℝ => k) (Ioc 0 y) :=
    continuous_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hp := logPlanck_integrable.mono_set (Ioc_subset_Ioi_self (a := y) (b := 0))
  exact ((((hc.add hl).sub hk).add hp).const_mul (boltzmann y))

lemma lowGain_integral {y : ℝ} (hy : 0 ≤ y) :
    (∫ k in Ioc 0 y, lowGain y k) =
      boltzmann y*(y^2/2 + ∫ k in Ioc 0 y, logPlanck k) := by
  have hc : IntervalIntegrable (fun _ => 1+y-log y) volume 0 y :=
    continuous_const.intervalIntegrable _ _
  have hl : IntervalIntegrable log volume 0 y := intervalIntegral.intervalIntegrable_log'
  have hk : IntervalIntegrable (fun k : ℝ => k) volume 0 y := continuous_id.intervalIntegrable _ _
  have hp : IntervalIntegrable logPlanck volume 0 y :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hy).mpr
      (logPlanck_integrable.mono_set Ioc_subset_Ioi_self)
  unfold lowGain
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hy,
    ← intervalIntegral.integral_of_le hy]
  erw [intervalIntegral.integral_add ((hc.add hl).sub hk) hp,
    intervalIntegral.integral_sub (hc.add hl) hk, intervalIntegral.integral_add hc hl,
    intervalIntegral.integral_const, integral_log, integral_id, smul_eq_mul]
  ring

lemma boltzmann_tail {y : ℝ} (hy : 0 ≤ y) :
    (∫ k in Ioi y, boltzmann k) = (y+1)*exp (-y) := by
  let F (k : ℝ) := -((k+1)*exp (-k))
  have hd (k : ℝ) : HasDerivAt F (boltzmann k) k := by
    have hh := hasDerivAt_id' k
    unfold F boltzmann
    convert (((hh.add_const 1).mul (hh.neg.exp)).neg) using 1
    dsimp only [Pi.neg_apply]
    ring
  have ht : Tendsto F atTop (𝓝 0) := by
    simpa [F, add_mul] using
      ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add tendsto_exp_neg_atTop_nhds_zero).neg
  have hn : ∀ k ∈ Ioi y, 0 ≤ boltzmann k :=
    fun k hk => mul_nonneg (hy.trans (le_of_lt hk)) (exp_pos _).le
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun k _ => hd k) hn ht]
  unfold F
  ring

lemma boltzmann_integrable {y : ℝ} (hy : 0 ≤ y) :
    IntegrableOn boltzmann (Ioi y) := by
  by_contra hn
  have he := boltzmann_tail hy
  rw [integral_undef hn] at he
  exact (by positivity : 0 < (y+1)*exp (-y)).ne he

/-- Conversion from the physical normalization to the logarithmic test. -/
theorem luminosity_scalar {τ : ℝ} (ht : 0 < τ) (G : ℝ → ℝ) :
    luminosity (scalar τ G) = 60/(π^2*τ^2) * ∫ k in Ioi 0, f₀ k * G k := by
  have he : Spectrum.total (scalar τ G) = (4*π^2/τ^2)*(∫ k in Ioi 0, f₀ k*G k) := by
    unfold Spectrum.total
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk
    have hk' : 0 < k := hk
    have hp := sub_pos.mpr (one_lt_exp_iff.mpr hk')
    unfold scalar Spectrum.p f₀
    field_simp
  rw [luminosity, he, planck_mass]
  field_simp
  ring

/-- Integrating the two tangent inequalities. The hypothesis on the log
budget enters only after integration. -/
theorem tangent_integral {G : ℝ → ℝ} {y c B : ℝ}
    (hm : Measurable G) (hp : ∀ k > 0, G k ∈ Ioc 0 1)
    (hi : IntegrableOn (fun k => -log (G k)) (Ioi 0))
    (hlog : (∫ k in Ioi 0, -log (G k)) ≤ B) (hy : 5 ≤ y)
    (hc : c ≤ ∫ k in Ioc 0 y, logPlanck k) :
    exp (-y)*(y*(y^2/2 + c - B) + y + 1) ≤ ∫ k in Ioi 0, f₀ k*G k := by
  let W (k : ℝ) := f₀ k*G k + boltzmann y*(-log (G k))
  have hy' : 0 < y := by linarith
  have hb : 0 < boltzmann y := mul_pos hy' (exp_pos _)
  have he := integrable_transmission hm hp
  have hw : IntegrableOn W (Ioi 0) := he.add (hi.const_mul _)
  have hl := setIntegral_mono_on (lowGain_integrable hy'.le)
    (hw.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc
    (fun k hk => low_tangent hy' hk.1 (hp k hk.1).1)
  have hu := setIntegral_mono_on (boltzmann_integrable hy'.le)
    (hw.mono_set (Ioi_subset_Ioi hy'.le)) measurableSet_Ioi
    (fun k hk => high_tangent (by linarith : 1 ≤ y) (le_of_lt hk) (hp k (hy'.trans hk)))
  rw [lowGain_integral hy'.le, ← intervalIntegral.integral_of_le hy'.le (f := W),
    ← intervalIntegral.integral_Ioi_sub_Ioi hw hy'.le] at hl
  rw [boltzmann_tail hy'.le] at hu
  have hs : boltzmann y*(y^2/2+c)+(y+1)*exp (-y) ≤ ∫ k in Ioi 0, W k := by
    have hc := mul_le_mul_of_nonneg_left hc hb.le
    linarith only [hc, hu, hl]
  unfold W at hs
  rw [integral_add he (hi.const_mul _), integral_const_mul] at hs
  have hh := mul_le_mul_of_nonneg_left hlog hb.le
  unfold boltzmann at hs hh
  linarith only [hs, hh]

theorem integral_lower {G : ℝ → ℝ} {y τ : ℝ}
    (hm : Measurable G) (hp : ∀ k > 0, G k ∈ Ioc 0 1)
    (hi : IntegrableOn (fun k => -log (G k)) (Ioi 0))
    (hlog : (∫ k in Ioi 0, -log (G k)) ≤ π^2/τ) (hy : 5 ≤ y) :
    exp (-y)*(y*(y^2/2 + 1.63 - π^2/τ) + y + 1) ≤ ∫ k in Ioi 0, f₀ k*G k := by
  exact tangent_integral hm hp hi hlog hy (logPlanck_lower hy).le

/-- From the unweighted log-transmission estimate to the actual high-
temperature luminosity. No endpoint tests are assumed. -/
theorem hot_luminosity {G : ℝ → ℝ} {τ : ℝ}
    (ht : τ ∈ Icc 0.65 1) (hm : Measurable G) (hp : ∀ k > 0, G k ∈ Ioc 0 1)
    (hi : IntegrableOn (fun k => -log (G k)) (Ioi 0))
    (hlog : (∫ k in Ioi 0, -log (G k)) ≤ π^2/τ) :
    1.1275 < luminosity (scalar τ G) := by
  obtain ⟨y,hy,hb⟩ := hotBound_uniform ht
  have ht' : 0 < τ := lt_of_lt_of_le (by norm_num) ht.1
  refine hb.trans_le ?_
  rw [luminosity_scalar ht']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    (integral_lower hm hp hi hlog hy) (by positivity : 0 ≤ 60/(π^2*τ^2)))
  unfold hotBound
  ring

theorem hot_uniform {G : ℝ → ℝ} {τ : ℝ}
    (ht : τ ∈ Icc 0.65 1) (hm : Measurable G) (hp : ∀ k > 0, G k ∈ Ioc 0 1)
    (hi : IntegrableOn (fun k => -log (G k)) (Ioi 0))
    (hlog : (∫ k in Ioi 0, -log (G k)) ≤ π^2/τ) :
    1+τ/8 < luminosity (scalar τ G) := by
  linarith only [ht.2, hot_luminosity ht hm hp hi hlog]

end HawkingRadiation.Uniform
