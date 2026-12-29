import HawkingRadiation.PrecisionArcAnchor

/-! # Certified finite contribution of the transition layer -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

variable {c : ℝ}

theorem z_abs (hc : c ∈ segment) : |z c| ≤ 0.54 := by
  have hh := abs_le.mp (z_close hc)
  have ht := abs_le.mp (optical_range hc)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2,ht.1,ht.2]

private theorem pow_close (hc : c ∈ segment) :
    |x c^4 - root.atC c^4| ≤ 11/10^15 := by
  have hx : |x c*x c| ≤ 9 := (prod_bound (x_abs hc) (x_abs hc)).trans (by norm_num)
  have hy : |root.atC c*root.atC c| ≤ 9 :=
    (prod_bound (root_abs hc) (root_abs hc)).trans (by norm_num)
  have hh := root_close meanA_interval hc
  have h₁ := close_prod hh hh (x_abs hc) (root_abs hc)
  rw [show x c^4 = x c*x c*(x c*x c) by ring,
    show root.atC c^4 = root.atC c*root.atC c*(root.atC c*root.atC c) by ring]
  exact (close_prod h₁ h₁ hx hy).trans (by norm_num)

private theorem fourth_abs {x : ℝ} (h : |x| ≤ 3) : |x^4| ≤ 81 := by
  rw [abs_pow]
  exact (pow_le_pow_left₀ (abs_nonneg _) h 4).trans (by norm_num)

theorem arc_slope (hc : c ∈ segment) :
    |z c*x c^4*exp (4*T c)*dz c - 8*integralPoly.diff.atC c| ≤ 1/10^13 := by
  have ha : |area.atC c| ≤ 1.2 := by
    rw [abs_le]
    constructor <;> linarith [(area_range hc).1,(area_range hc).2]
  have he : |exp (4*T c)| ≤ 1.3 := by
    rw [abs_of_pos (exp_pos _)]
    linarith only [(abs_le.mp (area_close hc)).2,(area_range hc).2]
  have h₀ : |z c*x c^4| ≤ 44 :=
    (prod_bound (z_abs hc) (fourth_abs (x_abs hc))).trans (by norm_num)
  have h₁ : |z c*x c^4-optical.atC c*root.atC c^4| ≤ 4/10^14 :=
    (close_prod (z_close hc) (pow_close hc) (z_abs hc)
      (fourth_abs (root_abs hc))).trans (by norm_num)
  have h₂ := close_prod h₁ (area_close hc) h₀ ha
  have h₃ := close_prod h₂ (dz_close hc) (prod_bound h₀ he) (optical_drange hc)
  have h₄ := integral_res hc
  rw [abs_sub_comm] at h₄
  exact (abs_sub_le _ _ _).trans ((add_le_add h₃ h₄).trans (by norm_num))

theorem arc_close (hc : c ∈ segment) : |arc c-integralPoly.atC c| ≤ 25/10^15 := by
  refine (path_error (F:=fun t => arc t-integralPoly.atC t)
    (f:=fun t => z t*x t^4*exp (4*T t)*dz t-8*integralPoly.diff.atC t)
    (b:=0) hc ?_ (fun t ht => (darc ht).fun_sub (integralPoly.deriv_atC t).hasDerivWithinAt)
    (fun _ ht => arc_slope ht)).trans (by norm_num)
  simp [arc_zero,integralPoly_start]

theorem arc_interval : arc (1/4) ∈ Icc 1.83943200031089 1.83943200031095 := by
  have hh := arc_close right
  rw [integralPoly_end,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

end HawkingRadiation.Precision.Harmonic
