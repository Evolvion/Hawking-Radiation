import HawkingRadiation.ReferenceWaveOsc
import HawkingRadiation.ReferenceWaveOuterFlux

/-! # Uniform Cauchy criterion for the oscillatory quadratic term

After removing an oscillatory boundary term, the derivative of the
remainder is bounded by an integrable majorant independent of the kernel.
-/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Osc

def bound (r : ℝ) := (12+4*log r)/r
def corner (L : ℝ → ℝ) (r : ℝ) := sin (2*r)*B L 2 r-cos (2*r)*A L 2 r
def correction (L : ℝ → ℝ) (r : ℝ) := 2*L r*corner L r

variable {L : ℝ → ℝ} {r s : ℝ}

namespace Kernel
variable (h : Kernel L)
include h

theorem small_A (hr : 0 < r) (c : ℝ) : |A L c r| ≤ |c|/2*r := by
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |c|/2) ?_).trans_eq
  · rw [sub_zero,abs_of_pos hr]
  rw [uIoc_of_le hr.le]
  intro x hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact div_le_div_of_nonneg_right (h.multiply hx.1 (abs_sin_le_abs.trans_eq
    (by rw [abs_mul,abs_of_pos hx.1]))) (by norm_num)

theorem small_B (hr : 0 < r) (c : ℝ) : |B L c r| ≤ |c|/2*r := by
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |c|/2) ?_).trans_eq
  · rw [sub_zero,abs_of_pos hr]
  rw [uIoc_of_le hr.le]
  intro x hx
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine div_le_div_of_nonneg_right (h.multiply hx.1 ?_) (by norm_num)
  simpa only [cos_zero,zero_sub,abs_neg,abs_mul,abs_of_pos hx.1] using abs_cos_sub_cos_le 0 (c*x)

theorem large_A (hr : 1 ≤ r) : |A L 2 r| ≤ 1 + log r := by
  have hh : |A L 2 r - A L 2 1| ≤ log r-log 1 := by
    refine Outer.compare hr ?_
    intro x hx
    have hu := zero_lt_one.trans_le hx.1
    refine ⟨_,_,h.dA hu 2,hasDerivAt_log hu.ne',?_⟩
    rw [abs_div,abs_mul,abs_of_nonneg (h.bound x hu).1,abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← one_div]
    linarith only [mul_le_mul (h.bound x hu).2 (abs_sin_le_one (2*x)) (abs_nonneg _)
      (by positivity),show 0 < 1/x by positivity]
  have hv := h.small_A zero_lt_one 2
  norm_num at hh hv
  linarith only [hh,hv,abs_sub_abs_le_abs_sub (A L 2 r) (A L 2 1)]

theorem large_B (hr : 1 ≤ r) : |B L 2 r| ≤ 1 + log r := by
  have hh : |B L 2 r - B L 2 1| ≤ log r-log 1 := by
    refine Outer.compare hr ?_
    intro x hx
    have hu := zero_lt_one.trans_le hx.1
    refine ⟨_,_,h.dB hu 2,hasDerivAt_log hu.ne',?_⟩
    rw [abs_div,abs_mul,abs_of_nonneg (h.bound x hu).1,abs_of_pos (by norm_num : (0:ℝ) < 2),
      ← one_div]
    have hc : |1-cos (2*x)| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [cos_le_one (2*x),neg_one_le_cos (2*x)]
    linarith only [mul_le_mul (h.bound x hu).2 hc (abs_nonneg _) (by positivity)]
  have hv := h.small_B zero_lt_one 2
  norm_num at hh hv
  linarith only [hh,hv,abs_sub_abs_le_abs_sub (B L 2 r) (B L 2 1)]

theorem corner_bound (hr : 1 ≤ r) : |corner L r| ≤ 2*(1+log r) := by
  unfold corner
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul]
  linarith only [mul_le_mul (abs_sin_le_one (2*r)) (h.large_B hr) (abs_nonneg _) zero_le_one,
    mul_le_mul (abs_cos_le_one (2*r)) (h.large_A hr) (abs_nonneg _) zero_le_one]

theorem correction_bound (hr : 1 ≤ r) : |correction L r| ≤ Osc.bound r := by
  have hp := zero_lt_one.trans_le hr
  rw [correction,abs_mul,abs_of_nonneg (by linarith [(h.bound r hp).1] : 0 ≤ 2*L r)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound r hp).2 (by norm_num))
    (h.corner_bound hr) (abs_nonneg _) (by positivity)).trans ?_
  unfold Osc.bound
  field_simp
  linarith

theorem dcorrection (hr : 1 ≤ r) :
    ∃ d, HasDerivAt (correction L) (Z L 2 r+d) r ∧ |d| ≤ (8+4*log r)/r^2 := by
  have hp := zero_lt_one.trans_le hr
  obtain ⟨d,hd,hd'⟩ := h.diff r hp
  have hu := (hasDerivAt_id' r).const_mul 2
  have hc := (hu.sin.fun_mul (h.dB hp 2)).fun_sub (hu.cos.fun_mul (h.dA hp 2))
  refine ⟨2*d*corner L r+L r^2*sin (2*r)*(1-2*cos (2*r)),?_,?_⟩
  · apply ((hd.const_mul 2).fun_mul hc).congr_deriv
    rw [h.Z_eq hp.le,corner]
    ring
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_mul,
    abs_of_nonneg (sq_nonneg (L r))]
  have he : |1-2*cos (2*r)| ≤ 3 := by
    rw [abs_le]
    constructor <;> linarith [cos_le_one (2*r),neg_one_le_cos (2*r)]
  refine (add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hd' (by norm_num))
      (h.corner_bound hr) (abs_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (h.bound r hp).1 (h.bound r hp).2 2)
      (abs_sin_le_one _) (abs_nonneg _) (by positivity)) he (abs_nonneg _)
      (by positivity))).trans ?_
  field_simp
  linarith

theorem cont_Z (c : ℝ) : ContinuousOn (Z L c) (Ioi 0) := by
  intro x hx
  have ha := (h.dA hx c).continuousAt
  have hb := (h.dB hx c).continuousAt
  have hu := h.cont hx
  refine ContinuousWithinAt.congr ?_ (fun _ hy => h.Z_eq (le_of_lt hy) c) (h.Z_eq (le_of_lt hx) c)
  exact (show ContinuousAt (fun v => 4*L v*(cos (c*v)*B L c v+sin (c*v)*A L c v)) x
    by fun_prop).continuousWithinAt

theorem bound_Z (hr : 0 < r) (c : ℝ) : |Z L c r| ≤ 2*|c| := by
  have hp := (h.bound r hr).1
  rw [Z,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*L r)]
  have hh : |∫ u in (0:ℝ)..r, L u*(cos (c*r)-cos (c*(r+u)))| ≤ |c| *r := by
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := |c|) ?_).trans_eq
    · rw [sub_zero,abs_of_pos hr]
    rw [uIoc_of_le hr.le]
    intro x hx
    rw [Real.norm_eq_abs]
    refine h.multiply hx.1 ((abs_cos_sub_cos_le _ _).trans_eq ?_)
    rw [mul_add,sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos hx.1]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left (h.bound r hr).2 (by norm_num)) hh
    (abs_nonneg _) (by positivity)).trans_eq (by field_simp)

theorem int_Z (hr : 0 ≤ r) (c : ℝ) : IntervalIntegrable (Z L c) volume 0 r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hr]
  refine Integrable.mono' (integrableOn_const (C := 2*|c|)
    (by rw [Real.volume_Ioc]; finiteness))
    (((h.cont_Z c).mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact h.bound_Z hx.1 c

theorem difference (hr : 1 ≤ r) (hs : r ≤ s) :
    |(∫ v in (0:ℝ)..s, Z L 2 v) - (∫ v in (0:ℝ)..r, Z L 2 v)| ≤ 2*Osc.bound r := by
  let F (x : ℝ) := (∫ v in (0:ℝ)..x, Z L 2 v) - correction L x
  have hh : |F s-F r| ≤ -Osc.bound s - -Osc.bound r := by
    refine Outer.compare (G := fun x => -Osc.bound x) hs ?_
    intro x hx
    have hu := hr.trans hx.1
    have hp := zero_lt_one.trans_le hu
    have hc := h.cont_Z 2
    have hd := intervalIntegral.integral_hasDerivAt_right (h.int_Z hp.le 2)
      (hc.stronglyMeasurableAtFilter isOpen_Ioi x hp) (hc.continuousAt (isOpen_Ioi.mem_nhds hp))
    obtain ⟨d,hd',hb⟩ := h.dcorrection hu
    refine ⟨_,(8+4*log x)/x^2,hd.fun_sub hd',?_,?_⟩
    · apply (((((hasDerivAt_log hp.ne').const_mul 4).const_add 12).fun_div
        (hasDerivAt_id' x) hp.ne').neg).congr_deriv
      field_simp
      ring
    rwa [sub_add_cancel_left,abs_neg]
  have hc := h.correction_bound hr
  have hd := h.correction_bound (hr.trans hs)
  rw [abs_le] at hh hc hd ⊢
  unfold F at hh
  constructor <;> linarith only [hh,hc,hd]

end Kernel
end HawkingRadiation.ReferenceWave.Osc
