import HawkingRadiation.ReferenceWaveOuterFinite
import HawkingRadiation.ReferenceWaveOsc
import HawkingRadiation.FlatIntegral

/-! # The inverse-radius sine and cosine primitives

The first integral has limit π/4. The second grows as half a logarithm.
Both have regular expansions at the origin despite their definitions
as integrals of singular kernels.
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

open Osc

def A := Osc.A (fun x => 1/x) 2
def B := Osc.B (fun x => 1/x) 2

variable {z : ℝ}

theorem A_eq (hz : 0 ≤ z) : A z = ∫ x in (0:ℝ)..z, sinc (2*x) := by
  unfold A Osc.A
  rw [intervalIntegral.integral_of_le hz,intervalIntegral.integral_of_le hz]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hp := hx.1
  dsimp only
  rw [sinc_of_ne_zero (by positivity)]
  field_simp

theorem B_eq (hz : 0 ≤ z) : B z = ∫ x in (0:ℝ)..z, x*sinc x^2 := by
  unfold B Osc.B
  rw [intervalIntegral.integral_of_le hz,intervalIntegral.integral_of_le hz]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x hx
  have hp := hx.1
  dsimp only
  rw [sinc_of_ne_zero hp.ne',cos_two_mul',sin_sq]
  field_simp
  rw [sin_sq]
  ring

theorem dA (hz : 0 < z) : HasDerivAt A (sin z*cos z/z) z := by
  apply (invKernel.dA hz 2).congr_deriv
  rw [sin_two_mul]
  ring

theorem dB (hz : 0 < z) : HasDerivAt B (sin z^2/z) z := by
  apply (invKernel.dB hz 2).congr_deriv
  rw [cos_two_mul',sin_sq]
  ring

theorem A_bound (hz : 0 ≤ z) : |A z| ≤ z := by
  rw [A_eq hz,← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const
    (C := 1) (fun x _ => by rw [Real.norm_eq_abs]; exact abs_sinc_le_one _)).trans_eq
      (by rw [one_mul,sub_zero,abs_of_nonneg hz])

theorem B_bound (hz : 0 ≤ z) : |B z| ≤ z := by
  rw [B_eq hz,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans_eq
  · rw [one_mul,sub_zero,abs_of_nonneg hz]
  rw [uIoc_of_le hz]
  intro x hx
  have hp := hx.1
  rw [Real.norm_eq_abs,show x*sinc x^2 = sin x*sinc x by
    rw [sinc_of_ne_zero hp.ne']; field_simp,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_sinc_le_one _)

theorem A_start (hz : 0 ≤ z) : |A z-z| ≤ 2*z^2 := by
  rw [A_eq hz]
  -- Use a uniform linear bound on the sinc error.
  have hc : Continuous (fun x : ℝ => sinc (2*x)) := by fun_prop
  have he : (∫ _ in (0:ℝ)..z, (1:ℝ)) = z := by simp
  have hi := intervalIntegral.integral_sub (hc.intervalIntegrable 0 z)
    (intervalIntegrable_const (c := (1:ℝ)) (μ := volume))
  rw [he] at hi
  rw [← hi,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*z) ?_).trans_eq
  · rw [sub_zero,abs_of_nonneg hz]; ring
  rw [uIoc_of_le hz]
  intro x hx
  have hx' := hx.1
  have hp := mul_pos (by norm_num : (0:ℝ) < 2) hx.1
  rw [Real.norm_eq_abs,sinc_of_ne_zero hp.ne',
    show sin (2*x)/(2*x)-1 = (sin (2*x)-2*x)/(2*x) by field_simp,
    abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (sin_linear hp.le).trans (by nlinarith only [mul_le_mul_of_nonneg_left hx.2 hp.le])

theorem B_start (hz : 0 ≤ z) : |B z-z^2/2| ≤ 2*z^3 := by
  have hc : Continuous (fun x : ℝ => x*sinc x^2) := by fun_prop
  have hi := intervalIntegral.integral_sub (hc.intervalIntegrable 0 z)
    ((continuous_id' (X := ℝ)).intervalIntegrable 0 z (μ := volume))
  rw [integral_id] at hi
  norm_num at hi
  rw [B_eq hz,← hi,← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*z^2) ?_).trans_eq
  · rw [sub_zero,abs_of_nonneg hz]; ring
  rw [uIoc_of_le hz]
  intro x hx
  have hp := hx.1
  rw [Real.norm_eq_abs,show x*sinc x^2 - x = (sin x - x)*(sinc x + 1) by
    rw [sinc_of_ne_zero hp.ne']; field_simp; ring,abs_mul]
  have hh : |sinc x + 1| ≤ 2 := (abs_add_le ..).trans (by
    linarith only [abs_sinc_le_one x,abs_one (α := ℝ)])
  exact (mul_le_mul (sin_linear hp.le) hh (abs_nonneg _) (sq_nonneg _)).trans
    (by linarith only [pow_le_pow_left₀ hp.le hx.2 2])

theorem A_zero : A 0 = 0 := by simp [A, Osc.A]
theorem B_zero : B 0 = 0 := by simp [B, Osc.B]

theorem A_cont : ContinuousOn A (Ici 0) := by
  have hc : Continuous (fun x : ℝ => sinc (2*x)) := by fun_prop
  exact ((intervalIntegral.continuous_primitive hc.intervalIntegrable 0).continuousOn).congr
    (fun _ hx => A_eq hx)

theorem B_cont : ContinuousOn B (Ici 0) := by
  have hc : Continuous (fun x : ℝ => x*sinc x^2) := by fun_prop
  exact ((intervalIntegral.continuous_primitive hc.intervalIntegrable 0).continuousOn).congr
    (fun _ hx => B_eq hx)

theorem A_limit : Tendsto A atTop (𝓝 (π/4)) := by
  let F (z : ℝ) := 4*A z - 2*sin z*sinc z
  have hi := Flat.cosine_deficit_integrable (by norm_num : (0:ℝ) ≤ 2)
  have hh := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
  rw [Flat.cosine_deficit (by norm_num),mul_div_cancel_right₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt F ((1-cos (2*x))/x^2) x := by
    have hu : HasDerivAt sinc ((cos x*x-sin x)/x^2) x := by
      have hv := (hasDerivAt_sin x).fun_div (hasDerivAt_id' x) hx.ne'
      rw [mul_one] at hv
      apply hv.congr_of_eventuallyEq
      filter_upwards [eventually_gt_nhds hx] with y hy using sinc_of_ne_zero hy.ne'
    apply (((dA hx).const_mul 4).fun_sub
      (((hasDerivAt_sin x).const_mul 2).fun_mul hu)).congr_deriv
    rw [sinc_of_ne_zero hx.ne',cos_two_mul']
    field_simp
    ring_nf
    rw [sin_sq]
    ring
  have hl : Tendsto (fun z => 2*sin z*sinc z) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    have he := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul 2
    rw [mul_zero] at he
    apply tendsto_const_nhds.squeeze' he (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
    rw [sinc_of_ne_zero hx.ne',abs_mul,abs_mul,abs_div,abs_of_pos hx,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact (mul_le_mul (mul_le_of_le_one_right (by norm_num : (0:ℝ)≤2) (abs_sin_le_one _))
      (div_le_div_of_nonneg_right (abs_sin_le_one _) hx.le) (by positivity)
      (by norm_num)).trans_eq (by ring)
  have he := (hh.add hl).div_const 4
  rw [add_zero] at he
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
  have hc : ContinuousOn F (Ici 0) := by have := A_cont; unfold F; fun_prop
  rw [id,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hz.le
    (hc.mono Icc_subset_Ici_self) (fun x hx => hd x hx.1)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self))]
  simp only [F,A_zero,sin_zero]
  ring

end HawkingRadiation.ReferenceWave.Outer
