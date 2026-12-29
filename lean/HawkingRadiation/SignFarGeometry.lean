import HawkingRadiation.SignFarTrial
import HawkingRadiation.WaveCertBounds

/-! # Normalized Schwarzschild geometry on the far interval -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

/-- Derivatives of the two charged-tail coefficients at fixed radius. -/
def tailA (R : ℝ) : ℝ := -2*(radius-1)/R
def tailB (R : ℝ) : ℝ := -(radius-1)*(3+4*(radius-1))/R^2

namespace FarEnd

variable {k R v : ℝ}

theorem large (hR : 8 ≤ R) : 1 < R := by linarith

theorem beyond (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) : radius < R/v := by
  rw [lt_div_iff₀ hv.1]
  unfold radius
  linarith only [hv.2,hR]

theorem far_speed (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    exteriorSpeed (scale*(R/v)) = farF (1/R) 0 v := by
  have hr := zero_lt_one.trans (large hR)
  have hh := hv.1
  rw [schwarzschild_speed,farF,zero_mul,add_zero]
  field_simp

theorem far_speed_bounds (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    1/2 ≤ farF (1/R) 0 v ∧ farF (1/R) 0 v ≤ 1 := by
  have hr := zero_lt_one.trans (large hR)
  have hh := hv.1
  rw [farF,zero_mul,add_zero,one_div R,inv_mul_eq_div]
  constructor
  · rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ hr]
    linarith only [hv.2,hR]
  exact sub_le_self _ (by positivity)

theorem speed_pos (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) : 0 < farF (1/R) 0 v :=
  lt_of_lt_of_le (by norm_num) (far_speed_bounds hR hv).1

theorem jump (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    tangent (R/v) = -farChange (tailA R) (tailB R) v / (farF (1/R) 0 v)^2 := by
  have hr := zero_lt_one.trans (large hR)
  have hh := hv.1
  have hs : 0 < R-v := sub_pos.mpr (hv.2.trans_lt (large hR))
  have ht := beyond hR hv
  rw [tangent,schwarzschild_tangent (radius_gt.trans ht) radius_gt,ite_eq_right ht.not_gt,
    farChange,tailA,tailB,farF,zero_mul,add_zero,show R/v-1 = (R-v)/v by field_simp,
    show 1-1/R*v = (R-v)/R by field_simp]
  field_simp
  ring

theorem source_eq (k : ℝ) (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    -R/v^2 * coupling k (R/v) = source (scale*k*R) (1/R) 0 (tailA R) (tailB R) v := by
  rw [coupling,jump hR hv,source]
  ring

theorem freq_eq (k : ℝ) (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    -R/v^2 * rate k (R/v) = freq (scale*k*R) (1/R) 0 v := by
  rw [freq,← far_speed hR hv,schwarzschild_speed,rate]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem potential_bound (hR : 8 ≤ R) (hz : 32 ≤ scale*k*R) (hv : v ∈ Ioo (0:ℝ) 1) :
    |v*farG (1/R) 0 v/(scale*k*R)| ≤ 1/2 := by
  have hr := zero_lt_one.trans (large hR)
  have hz' : 0 < scale*k*R := by linarith
  rw [farG,mul_zero,zero_mul,add_zero,abs_div,abs_of_pos hz',abs_mul,abs_neg,
    abs_of_pos hv.1,abs_of_pos (by positivity : 0 < 1/R),div_le_iff₀ hz']
  have hu := mul_le_of_le_one_left (by positivity : 0 ≤ 1/R) hv.2.le
  exact hu.trans ((div_le_iff₀ hr).mpr (by nlinarith only [hz,hR]))

theorem jump_bound (hR : 8 ≤ R) (hv : v ∈ Ioc (0:ℝ) 1) :
    |farChange (tailA R) (tailB R) v| ≤ v/1000 := by
  have hr := zero_lt_one.trans (large hR)
  have hh := hv.1
  have ha : |tailA R| ≤ 1/2000 := by
    rw [tailA,abs_div,abs_of_pos hr,div_le_iff₀ hr]
    norm_num [radius]
    linarith
  have hb : |tailB R| ≤ 1/2000 := by
    rw [tailB,abs_div,abs_of_pos (by positivity : 0 < R^2),div_le_iff₀ (by positivity)]
    norm_num [radius]
    nlinarith
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_neg,abs_mul,abs_of_pos hh,abs_of_pos (sq_pos_of_pos hh)]
  linarith only [mul_le_mul_of_nonneg_right ha hh.le,mul_le_mul_of_nonneg_right hb (sq_nonneg v),
    pow_le_of_le_one hh.le hv.2 (by decide : (2:ℕ) ≠ 0)]

theorem coupling_bound (hR : 8 ≤ R) (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48)
    (hv : v ∈ Ioc (0:ℝ) 1) : |-R/v^2 * coupling k (R/v)| ≤ 1/v := by
  have hh := hv.1
  have hs := speed_pos hR hv
  have hz' : 0 < scale*k*R := by linarith
  rw [source_eq k hR hv,source,abs_div,abs_mul,abs_of_pos hz',
    abs_of_pos (by positivity : 0 < v^2*farF (1/R) 0 v^2)]
  apply le_trans (div_le_div_of_nonneg_right (mul_le_mul hZ (jump_bound hR hv) (abs_nonneg _)
    (by norm_num)) (by positivity : 0 ≤ v^2*farF (1/R) 0 v^2))
  field_simp
  nlinarith only [(far_speed_bounds hR hv).1]

theorem column_bound (hk : 0 < k) (hw : scale*k ≤ 4) (hR : 8 ≤ R)
    (hz : 32 ≤ scale*k*R) (hv : v ∈ Ioc (0:ℝ) 1) : N (actualY k (R/v)) ≤ 4000*v := by
  have hh := hv.1
  have hz' : 0 < scale*k*R := by linarith
  have hl : 1 ≤ scale*k*(R/v) := by
    rw [← mul_div_assoc,le_div_iff₀ hh]
    linarith only [hv.2,hz]
  have hi := N_col_tail (P := outer k) (Q := inner k) (baseModes 1).speed
    ((baseModes 1).out hk) ((baseModes 1).inc hk) scale_pos hk (radius_gt.trans (beyond hR hv)) hl
  rw [← W_eq k (by norm_num : (1:ℝ)<2),← mul_div_assoc] at hi
  refine hi.trans ?_
  rw [div_div_eq_mul_div,div_le_iff₀ hz']
  nlinarith only [mul_le_mul_of_nonneg_right (W_upper hk hw) hh.le,
    mul_le_mul_of_nonneg_right hz hh.le,hh]

end FarEnd

end HawkingRadiation.Response.Endpoint
