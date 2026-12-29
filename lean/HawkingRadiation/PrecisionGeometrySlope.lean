import HawkingRadiation.PrecisionGeometryIntegral
import HawkingRadiation.FiniteThermal

/-! # Locating the calibrated slope

The exponent is antitone, so a single integral evaluation at the
rational center bounds the two directions of displacement. The
Planck moment is kept as an explicit input to the numerical bounds.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Precision
open Support

private theorem exp_neg_aux {x y : ℝ} (hx : 0 ≤ x) :
    exp (-x) - exp (-y) ≤ |x-y| := by
  have h := (le_div_iff₀ (exp_pos (-x))).mp
    (show -y- -x+1 ≤ exp (-y) / exp (-x) by rw [← exp_sub]; exact add_one_le_exp _)
  have ht := mul_le_mul (neg_le_abs (x-y)) (exp_le_one_iff.mpr (neg_nonpos.mpr hx))
    (exp_pos _).le (abs_nonneg _)
  linarith only [h,ht]

theorem exp_neg_stable {x y a b v : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x-y| ≤ a) (h₀ : |exp (-y)-v| ≤ b) : |exp (-x)-v| ≤ a+b := by
  have ht := exp_neg_aux (y := x) hy
  rw [abs_sub_comm] at ht
  exact (abs_sub_le _ (exp (-y)) _).trans (add_le_add
    ((abs_le.mpr ⟨by linarith only [ht], exp_neg_aux hx⟩).trans h) h₀)

private theorem exp_center :
    |exp (-0.06074834275400055666)-0.94106003455581539924| ≤ 1/10^20 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(-0.06074834275400055666:ℝ)| ≤ 1)
    (by decide : 0 < 12))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

theorem center_cost :
    exp (-costExponent center) ∈ Icc 0.94106003455581539916 0.94106003455581539932 := by
  have hc : (1/4:ℝ) ∈ Icc (0:ℝ) (1/4) := by norm_num
  have hg := G_error center_mem hc
  have ht := T_error center_mem hc
  rw [gl_right,error,sub_self,abs_zero] at hg
  rw [nl_right,error,sub_self,abs_zero,T] at ht
  have h : |costExponent center-0.06074834275400055666| ≤ 7/10^20 := by
    rw [costExponent,abs_le]
    constructor <;> linarith only [(abs_le.mp ht).1,(abs_le.mp ht).2,
      (abs_le.mp hg).1,(abs_le.mp hg).2]
  have hv := abs_le.mp (exp_neg_stable
    (by linarith [(costExponent_bounds center_mem).1]) (by norm_num) h exp_center)
  constructor <;> linarith only [hv.1,hv.2]

theorem moment_eq : seriesMoment = 2*π^2*Finite.meanA := by
  rw [seriesMoment, Finite.meanA,show Finite.zetaFive = zetaFive by rfl]
  field_simp
  ring

theorem stationarity : (1+lStar*exp (-costExponent lStar))*(π*Finite.meanA) = 3 := by
  have h := lStar_eq
  rw [slopeLHS,moment_eq] at h
  apply mul_right_cancel₀ (show 4*π≠0 by positivity)
  linarith only [h]

theorem lStar_close (hm : Finite.meanA ∈ Icc 0.60991826737148412 0.60991826737148413) :
    |lStar-center| ≤ 14/10^18 := by
  have hp : 0 ≤ lStar := by linarith [lStar_mem.1]
  have ha : 0 ≤ Finite.meanA := by linarith [hm.1]
  have h₁ := mul_le_mul pi_gt_d20.le hm.1 (by norm_num) pi_pos.le
  have h₂ := mul_le_mul pi_lt_d20.le hm.2 ha (by norm_num)
  rw [abs_le]
  constructor
  · by_contra! h
    have hc : lStar < center-14/10^18 := by linarith
    have he := exp_le_exp.mpr (neg_le_neg (costExponent_antitone lStar_mem center_mem
      (show lStar ≤ center by linarith)))
    have hd := mul_le_mul hc.le (he.trans center_cost.2)
      (exp_pos _).le (by norm_num [center])
    have hv := mul_le_mul (add_le_add_right hd 1) h₂ (by positivity) (by norm_num [center])
    rw [stationarity] at hv
    norm_num [center] at hv
  · by_contra! h
    have hc : center+14/10^18 < lStar := by linarith
    have he := exp_le_exp.mpr (neg_le_neg (costExponent_antitone center_mem lStar_mem
      (show center ≤ lStar by linarith)))
    have hd := mul_le_mul hc.le (center_cost.1.trans he) (by norm_num) hp
    have hv := mul_le_mul (add_le_add_right hd 1) h₁ (by norm_num) (by positivity)
    rw [stationarity] at hv
    norm_num [center] at hv

theorem lStar_enclosure (hm : Finite.meanA ∈ Icc 0.60991826737148412 0.60991826737148413) :
    lStar ∈ Icc 0.60109686576183 0.60109686576184 := by
  have h := abs_le.mp (lStar_close hm)
  rw [center] at h
  constructor <;> linarith only [h.1,h.2]

theorem error_at_star (hm : Finite.meanA ∈ Icc 0.60991826737148412 0.60991826737148413) :
    error lStar ≤ 43/10^18 := by
  rw [error]
  linarith only [lStar_close hm]

end HawkingRadiation.Precision
