import HawkingRadiation.ReferenceWaveOuterStart

/-! # Convergence of the subtracted charged kernel -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open ReferenceWave

open ReferenceWave.Outer

def pole (k x : ℝ) := (1-sinc (k*x)^2)/x^3

variable {k x : ℝ}

theorem pole_near (hk : 0 < k) :
    IntervalIntegrable (fun x => pole k x-k^2/3/x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hi : IntegrableOn (fun _ => 3*k^3) (Ioc (0:ℝ) 1) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  apply hi.mono' (Measurable.aestronglyMeasurable (by unfold pole; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp := hx.1
  have he : pole k x-k^2/3/x = (1-sinc (k*x)^2-(k*x)^2/3)/x^3 := by
    unfold pole; field_simp
  rw [Real.norm_eq_abs,he,abs_div,abs_of_pos (pow_pos hp _),div_le_iff₀ (pow_pos hp _)]
  exact (sinc_local (mul_pos hk hp)).2.trans_eq (by ring)

theorem pole_far (_hk : 0 < k) : IntegrableOn (pole k) (Ioi 1) := by
  have hi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)
  apply hi.mono' (Measurable.aestronglyMeasurable (by unfold pole; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := zero_lt_one.trans hx
  have hs := pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one (k*x)) (n:=2)
  rw [← abs_pow,abs_of_nonneg (sq_nonneg _)] at hs
  rw [pole,Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp _),
    abs_of_nonneg (sub_nonneg.mpr hs),rpow_neg hp.le,
    show (3:ℝ)=(↑(3:ℕ) : ℝ) by norm_num,rpow_natCast,← one_div]
  exact div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (pow_pos hp _).le

end HawkingRadiation.Charged
