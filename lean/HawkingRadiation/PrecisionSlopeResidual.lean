import HawkingRadiation.PrecisionGeometry
import HawkingRadiation.LayerCurve

/-! # Residual for the implicitly differentiated stationary root

After multiplying the differentiated equation by the cube of the root,
the residual is a polynomial on the same normalized charge interval.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Precision
open Poly Layer

def rcClear := (C (-36)-C 4*l0)*root*root*root+C 40*root*root+C 16*(l0-C 3)*arg*root

def rxClear := (C (-16)*root+C 24+C 8*l0)*root*root*root-C 40*arg*root+
  C 16*(C 3-l0)*arg*arg

def xcResidual := rxClear*(C 8*root.diff)+rcClear

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem xc_checked : small xcResidual 17 = true := by decide +kernel

theorem root_diff_checked : bounded (C 8*root.diff) 9 4 = true := by decide +kernel

variable {c : ℝ}

theorem root_diff_bound' (hc : c ∈ Icc (0:ℝ) (1/4)) : |8 * root.diff.atC c| ≤ 9/4 := by
  simpa only [eval_mul,eval_C,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,atC]
    using bounded_spec root_diff_checked (by decide) (normalize hc)

theorem root_diff_bound (hc : c ∈ Icc (0:ℝ) (1/4)) : |8 * root.diff.atC c| ≤ 3 :=
  (root_diff_bound' hc).trans (by norm_num)

theorem xc_residual (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |Rx center (root.atC c) c * (8*root.diff.atC c) + Rc center (root.atC c) c|
      ≤ 1/10^18 := by
  have hh := small_spec xc_checked (normalize hc)
  simp only [xcResidual,rxClear,rcClear,eval_add,eval_sub,eval_mul,eval_C,eval_arg,eval_l0,
    Int.cast_ofNat,Int.cast_neg] at hh
  rw [← atC,← atC] at hh
  have hp : 0 < root.atC c := by linarith [(root_mem hc).1]
  have hs : (10:ℝ) ≤ (root.atC c)^3 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) (root_mem hc).1 3)
  have he : |(root.atC c)^3*(Rx center (root.atC c) c * (8*root.diff.atC c) +
      Rc center (root.atC c) c)| ≤ 1/10^17 := by
    refine le_trans (le_of_eq ?_) hh
    congr 1
    unfold Rx Support.slope Rc
    field_simp
    ring
  rw [abs_mul,abs_of_pos (by positivity : 0 < (root.atC c)^3)] at he
  linarith only [he,mul_le_mul_of_nonneg_right hs
    (abs_nonneg (Rx center (root.atC c) c * (8*root.diff.atC c) + Rc center (root.atC c) c))]

end HawkingRadiation.Precision
