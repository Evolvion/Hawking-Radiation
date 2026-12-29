import HawkingRadiation.FiniteLinear
import HawkingRadiation.Thermodynamics

/-! # The optical kernel and its Planck average

Integrating by parts first reduces the positive cosine integral to the
convergent sine transform. Both boundary terms and integrability of
the positive kernel are checked before evaluation.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Throat

def kernel (a t : ℝ) := (1-cos (a*t)) * exp t / (exp t-1)^2
private def boundary (a t : ℝ) := (1-cos (a*t)) / (exp t-1)

theorem kernel_nonneg (a t : ℝ) : 0 ≤ kernel a t :=
  div_nonneg (mul_nonneg (sub_nonneg.mpr (cos_le_one _)) (exp_pos _).le) (sq_nonneg _)

theorem cos_bound (x : ℝ) : 1 - cos x ≤ x^2/2 := by
  have hs := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs (x := x/2)) 2
  rw [sq_abs, sq_abs] at hs
  have hc := cos_two_mul' (x/2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hc
  linarith [sin_sq_add_cos_sq (x/2)]

private theorem boundary_nonneg (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ boundary a t :=
  div_nonneg (sub_nonneg.mpr (cos_le_one _)) (sub_nonneg.mpr (one_le_exp_iff.mpr ht))

private theorem boundary_zero (a : ℝ) : ContinuousWithinAt (boundary a) (Ici 0) 0 := by
  have h : Tendsto (fun t : ℝ => a^2*t/2) (𝓝[≥] 0) (𝓝 0) := by
    simpa using (((continuousAt_id.tendsto (x := (0:ℝ))).mono_left
      (nhdsWithin_le_nhds (s := Ici 0))).const_mul (a^2)).div_const 2
  unfold ContinuousWithinAt
  rw [show boundary a 0 = 0 by simp [boundary]]
  apply tendsto_const_nhds.squeeze' h
  · filter_upwards [self_mem_nhdsWithin] with t ht using boundary_nonneg a ht
  · filter_upwards [self_mem_nhdsWithin] with t ht
    rcases (show 0 ≤ t from ht).eq_or_lt with h₀ | h₀
    · simp [← h₀, boundary]
    apply (div_le_iff₀ (Spectrum.exp_sub_one_pos h₀)).mpr
    have h₁ := mul_le_mul_of_nonneg_left (show t ≤ exp t - 1 by linarith [add_one_le_exp t])
      (show 0 ≤ a^2*t/2 by positivity)
    linarith only [cos_bound (a*t),h₁]

private theorem boundary_infty (a : ℝ) : Tendsto (boundary a) atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => exp t - 1) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_exp_atTop.atTop_add
      (tendsto_const_nhds (x := (-1:ℝ)))
  apply tendsto_const_nhds.squeeze' ((tendsto_const_nhds (x := (2:ℝ))).div_atTop h)
  · filter_upwards [eventually_ge_atTop 0] with t ht using boundary_nonneg a ht
  · filter_upwards [eventually_gt_atTop 0] with t ht
    exact div_le_div_of_nonneg_right (by linarith [neg_one_le_cos (a*t)])
      (Spectrum.exp_sub_one_pos ht).le

private def antiderivative (a t : ℝ) :=
  a * (∫ u in (0:ℝ)..t, sin (a*u)/(exp u-1)) - boundary a t

private theorem anti_cont (a : ℝ) : ContinuousWithinAt (antiderivative a) (Ici 0) 0 := by
  have hi := (Finite.sine_integrable a).mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hci := (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi
  rw [← uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] at hci
  have hc := intervalIntegral.continuousOn_primitive_interval hci
  rw [uIcc_of_le zero_le_one] at hc
  exact ((continuousWithinAt_const (b := a)).mul ((hc 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE zero_lt_one))).sub (boundary_zero a)

private theorem anti_deriv (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (antiderivative a) (kernel a t) t := by
  have he := Spectrum.exp_sub_one_pos ht
  have hi := (Finite.sine_integrable a).mono_set (show Ioc 0 t ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hm : Measurable (fun u : ℝ => sin (a*u)/(exp u-1)) := by fun_prop
  have hc := intervalIntegral.integral_hasDerivAt_right
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr hi)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter
    (by fun_prop (disch := exact he.ne'))
  have hb := (((hasDerivAt_id' t).const_mul a).cos.const_sub 1).fun_div
    ((hasDerivAt_exp t).sub_const 1) he.ne'
  apply ((hc.const_mul a).fun_sub hb).congr_deriv
  unfold kernel
  field_simp
  ring

theorem kernel_integral {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, kernel a t) = a * Finite.sineFactor a := by
  have hi := intervalIntegral_tendsto_integral_Ioi 0 (Finite.sine_integrable a) tendsto_id
  rw [Finite.sine_transform ha] at hi
  have ht := (hi.const_mul a).sub (boundary_infty a)
  have he := integral_Ioi_of_hasDerivAt_of_nonneg (anti_cont a) (fun _ hx => anti_deriv a hx)
    (fun t _ => kernel_nonneg a t) ht
  simpa [antiderivative, boundary] using he

/-- Limiting optical density with the core lapse factored out. -/
def W (s : ℝ) := (4 * π)^2 * exp (4 * π * s) / (exp (4 * π * s) - 1)^2
def loss (k : ℝ) := 2 * ∫ s in Ioi 0, (1 - cos (2 * k * s)) * W s

theorem loss_eq {k : ℝ} (hk : 0 < k) : loss k = 4 * π * Spectrum.b k := by
  let a := k / (2*π)
  have ha : 0 < a := by unfold a; positivity
  have he (s : ℝ) : (1 - cos (2*k*s)) * W s = (4*π)^2 * kernel a (4*π*s) := by
    have hh : a * (4*π*s) = 2*k*s := by unfold a; field_simp; ring
    rw [W, kernel, hh]
    ring
  unfold loss
  simp_rw [he]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (kernel a) 0 (by positivity),
    mul_zero, smul_eq_mul, kernel_integral ha, Finite.sineFactor, Spectrum.b_eq_coth hk,
    show π*a = k/2 by unfold a; field_simp]
  unfold a
  field_simp

/-- This is the throat constant H, including the factor 4π in τ/t. -/
theorem average_loss :
    (∫ k in Ioi 0, loss k * (15*Spectrum.p k/π^4)) = 12*π - 2*Support.seriesMoment := by
  have h : (∫ k in Ioi 0, loss k * (15*Spectrum.p k/π^4)) =
      4*π * (∫ k in Ioi 0, Spectrum.correction 0 1 k * (15*Spectrum.p k/π^4)) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk
    dsimp only
    rw [loss_eq hk, Spectrum.correction]
    ring
  rw [h, integrated_slope, mul_div_cancel₀ _ (by positivity : 4*π ≠ 0), cost]
  ring

end HawkingRadiation.Throat
