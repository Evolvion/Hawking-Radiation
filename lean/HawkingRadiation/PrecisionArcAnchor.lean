import HawkingRadiation.PrecisionArcSlope

/-! # Initial value and propagation of the optical coordinate -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

open HawkingRadiation.Finite.Precision

private theorem left_low :
    0.44259132241776158329 ≤ -log (1-1/2.7961834654349066) := by
  have hh := certificate (logDiv_ok (by decide : 0 < 45923669308698132)
    (by decide : 3*10000000000000000 ≤ 45923669308698132) 22)
    44259132241776158329 44259132241776158330 (by decide +kernel)
  rw [← log_inv]
  norm_num at hh ⊢
  exact hh.1

private theorem left_high :
    -log (1-1/2.7961834654349062) ≤ 0.44259132241776166294 := by
  have hh := certificate (logDiv_ok (by decide : 0 < 45923669308698124)
    (by decide : 3*10000000000000000 ≤ 45923669308698124) 22)
    44259132241776166293 44259132241776166294 (by decide +kernel)
  rw [← log_inv]
  norm_num at hh ⊢
  exact hh.2

theorem optical_initial : |z 0-optical.atC 0| ≤ 1/10^16 := by
  have hr : |x 0-root.atC 0| ≤ 1/10^16 := root_close meanA_interval left
  rw [root_start,abs_le] at hr
  have hlo : 2.7961834654349062 ≤ x 0 := by linarith only [hr.1]
  have hhi : x 0 ≤ 2.7961834654349066 := by linarith only [hr.2]
  have h₀ : 0 < 1-1/x 0 := sub_pos.mpr ((div_lt_one (xp left)).mpr (by linarith only [hlo]))
  have h₁ := log_le_log h₀ (sub_le_sub_left (one_div_le_one_div_of_le (xp left) hhi) 1)
  have h₂ := log_le_log (by norm_num : (0:ℝ) < 1-1/2.7961834654349062)
    (sub_le_sub_left (one_div_le_one_div_of_le (by norm_num) hlo) 1)
  rw [z_zero,optical_start,abs_le]
  constructor <;> linarith only [h₁,h₂,left_low,left_high]

theorem path_error {F f : ℝ → ℝ} {a b c : ℝ} (hc : c ∈ segment)
    (h₀ : |F 0| ≤ b) (hd : ∀ t ∈ segment, HasDerivWithinAt F (f t) segment t)
    (hf : ∀ t ∈ segment, |f t| ≤ a) : |F c| ≤ b + a/4 := by
  have ha := (abs_nonneg _).trans (hf 0 left)
  have hu := (convex_Icc (0:ℝ) (1/4)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun t ht => by rw [Real.norm_eq_abs]; exact hf t ht) left hc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero,abs_of_nonneg hc.1] at hu
  have hv := hu.trans (mul_le_mul_of_nonneg_left hc.2 ha)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,
    (abs_le.mp h₀).1,(abs_le.mp h₀).2]

theorem z_close {c : ℝ} (hc : c ∈ segment) : |z c-optical.atC c| ≤ 4/10^16 := by
  exact (path_error (F:=fun t => z t-optical.atC t)
    (f:=fun t => dz t-8*optical.diff.atC t) hc optical_initial
    (fun t ht => (dz_at ht).fun_sub (optical.deriv_atC t).hasDerivWithinAt)
    (fun _ ht => dz_close ht)).trans (by norm_num)

end HawkingRadiation.Precision.Harmonic
