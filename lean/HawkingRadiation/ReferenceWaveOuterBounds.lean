import HawkingRadiation.ReferenceWaveOuterPrimitive

/-! # Absolute convergence on the two sides of the subtraction radius -/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

variable {z x k : ℝ}

theorem sinc_bound (hz : 0 < z) : |sinc z-1| ≤ z := by
  rw [sinc_of_ne_zero hz.ne',show sin z/z-1 = (sin z-z)/z by field_simp,abs_div,abs_of_pos hz,
    div_le_iff₀ hz]
  exact (sin_linear hz.le).trans_eq (by ring)

theorem sinc_error (hz : 0 < z) : |sinc z - 1 + z^2/6| ≤ 2*z^3 := by
  have hh := mul_le_mul (sinc_bound hz) (sinc_local hz).1 (abs_nonneg _) hz.le
  rw [← sq,sq_abs] at hh
  have he := abs_le.mp (sinc_local hz).2
  rw [abs_le]
  constructor <;> linarith only [hh,he.1,he.2,sq_nonneg (sinc z - 1),pow_nonneg hz.le 3]

theorem U_factor (hz : 0 < z) :
    U z/z^3 = sinc z^2*(A z/z) - sinc (2*z)*(B z/z^2) := by
  rw [U,sinc_of_ne_zero hz.ne',sinc_of_ne_zero (by positivity),sin_two_mul]
  field_simp

theorem U_start (hz : 0 < z) : |U z/z^3-1/2| ≤ 7*z := by
  have h₁ : |sinc z^2*(A z/z-1)| ≤ 2*z := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _)
      (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_sinc_le_one _))).trans
    rw [show A z/z-1=(A z-z)/z by field_simp,abs_div,abs_of_pos hz,div_le_iff₀ hz]
    exact (A_start hz.le).trans_eq (by ring)
  have h₂ : |sinc (2*z)*(B z/z^2-1/2)| ≤ 2*z := by
    rw [abs_mul]
    apply (mul_le_of_le_one_left (abs_nonneg _) (abs_sinc_le_one _)).trans
    rw [show B z/z^2-1/2=(B z-z^2/2)/z^2 by field_simp,
      abs_div,abs_of_pos (by positivity : 0 < z^2),div_le_iff₀ (by positivity)]
    exact (B_start hz.le).trans_eq (by ring)
  have h₃ : |sinc z^2-1| ≤ 2*z := by
    rw [show sinc z^2-1=(sinc z-1)*(sinc z+1) by ring,abs_mul]
    have hm : |sinc z+1| ≤ 2 := (abs_add_le ..).trans
      (by linarith only [abs_sinc_le_one z,abs_one (α := ℝ)])
    exact (mul_le_mul (sinc_bound hz) hm (abs_nonneg _) hz.le).trans_eq (by ring)
  have h₄ := sinc_bound (by positivity : 0 < 2*z)
  rw [U_factor hz,abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    (abs_le.mp h₄).1,(abs_le.mp h₄).2]

theorem F_bound (hz : 0 < z) : |F z-11/3/z| ≤ 135 := by
  have he : F z-11/3/z =
      (-(1-sinc z^2-z^2/3) + 3*(sinc (2*z)-1+(2*z)^2/6) +
        12*z^2*(U z/z^3-1/2)) / z^3 := by
    rw [F,sinc_of_ne_zero hz.ne',sinc_of_ne_zero (by positivity),sin_two_mul]
    field_simp
    ring
  rw [he,abs_div,abs_of_pos (by positivity : 0 < z^3),div_le_iff₀ (by positivity)]
  have h₁ := abs_le.mp (sinc_local hz).2
  have h₂ := abs_le.mp (sinc_error (by positivity : 0 < 2*z))
  have h₃ := abs_le.mp (U_start hz)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,
    mul_le_mul_of_nonneg_left h₃.1 (sq_nonneg z),mul_le_mul_of_nonneg_left h₃.2 (sq_nonneg z)]

theorem far_bound (hz : 0 < z) : |F z| ≤ 32/z^3 := by
  have hs : |sin z*cos z| ≤ z := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans
      (abs_sin_le_abs.trans_eq (abs_of_pos hz))
  have hu : |U z| ≤ z+z := by
    apply (abs_sub ..).trans
    rw [abs_mul,abs_mul (sin z*cos z),abs_pow,abs_mul]
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _)
      (pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))).trans (A_bound hz.le)) ?_
    exact (mul_le_of_le_one_left (abs_nonneg _) ((mul_le_of_le_one_left
      (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _))).trans (B_bound hz.le)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs.trans_eq (abs_of_pos hz)) 2
  rw [sq_abs] at h₁
  rw [F,abs_le]
  constructor <;> field_simp <;>
    linarith only [h₁,sq_nonneg (sin z),sq_nonneg z,
      mul_le_mul_of_nonneg_left (abs_le.mp hu).1 hz.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hu).2 hz.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hs).1 hz.le,
      mul_le_mul_of_nonneg_left (abs_le.mp hs).2 hz.le]

theorem near_integrable (m : ℝ) (hk : 0 < k) :
    IntervalIntegrable (fun x => density1 m k x - drift k m/x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hc : ContinuousOn (fun x => density1 m k x - drift k m/x) (Ioc 0 1) :=
    ((density1_cont m hk).mono Ioc_subset_Ioi_self).sub
      (continuousOn_const.div continuousOn_id (fun _ hx => hx.1.ne'))
  apply Integrable.mono' (integrableOn_const (C := |m*k^3| * 135)
    (by rw [Real.volume_Ioc]; finiteness)) (hc.aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hp := hx.1
  have he : density1 m k x-drift k m/x = m*k^3*(F (k*x)-11/3/(k*x)) := by
    rw [density1_eq m hk hp,drift]
    field_simp
  rw [Real.norm_eq_abs,he,abs_mul]
  exact mul_le_mul_of_nonneg_left (F_bound (mul_pos hk hp)) (abs_nonneg _)

theorem tail_integrable (m : ℝ) (hk : 0 < k) :
    IntegrableOn (density1 m k) (Ioi 1) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul (|m| * 32)
  apply Integrable.mono' hi (((density1_cont m hk).mono (Ioi_subset_Ioi zero_le_one)).aestronglyMeasurable
    measurableSet_Ioi)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := zero_lt_one.trans (show 1 < x from hx)
  rw [Real.norm_eq_abs,density1_eq m hk hp,abs_mul,
    rpow_neg hp.le,show (3:ℝ)=(↑(3:ℕ):ℝ) by norm_num,rpow_natCast]
  apply (mul_le_mul_of_nonneg_left (far_bound (mul_pos hk hp)) (abs_nonneg _)).trans_eq
  rw [abs_mul,abs_of_pos (by positivity : 0 < k^3)]
  field_simp

end HawkingRadiation.ReferenceWave.Outer
