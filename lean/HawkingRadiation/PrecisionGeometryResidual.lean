import HawkingRadiation.PrecisionGeometryRoot

/-! # Kernel checks for the two primitive derivatives -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision
open Poly

set_option maxRecDepth 4096
set_option maxHeartbeats 800000

theorem rG_checked : small rG 19 = true := by decide +kernel
theorem rN_checked : small rN 19 = true := by decide +kernel
theorem gl_checked : bounded (C 8*gl.diff) 1 10 = true := by decide +kernel
theorem nl_checked : bounded (C 8*nl.diff) 1 5 = true := by decide +kernel

variable {c : ℝ}

theorem gl_bound (hc : c ∈ Icc (0:ℝ) (1/4)) : |8 * gl.diff.atC c| ≤ 1/10 := by
  simpa only [eval_mul,eval_C,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,atC]
    using bounded_spec gl_checked (by decide) (normalize hc)

theorem nl_bound (hc : c ∈ Icc (0:ℝ) (1/4)) : |8 * nl.diff.atC c| ≤ 1/5 := by
  simpa only [eval_mul,eval_C,Int.cast_ofNat,Nat.cast_ofNat,Nat.cast_one,atC]
    using bounded_spec nl_checked (by decide) (normalize hc)

theorem den_eval (hc : c ∈ Icc (0:ℝ) (1/4)) :
    den.atC c = root.atC c * Support.D (root.atC c) c := by
  have hp : 0 < root.atC c := by linarith [(root_mem hc).1]
  rw [atC]
  simp only [den,eval_mul,eval_add,eval_sub,eval_C,eval_arg,Int.cast_ofNat]
  rw [← atC]
  unfold Support.D
  field_simp

theorem gl_residual (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |root.atC c * (8*gl.diff.atC c * Support.D (root.atC c) c - 1)| ≤ 1/10^19 := by
  have hh := small_spec rG_checked (normalize hc)
  simp only [rG,eval_sub,eval_mul,eval_C,Int.cast_ofNat] at hh
  rw [← atC,← atC,← atC,den_eval hc] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  ring

theorem nl_residual (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |root.atC c * (8*nl.diff.atC c * Support.D (root.atC c) c - Support.N (root.atC c) c)|
      ≤ 1/10^19 := by
  have hh := small_spec rN_checked (normalize hc)
  simp only [rN,eval_sub,eval_mul,eval_add,eval_C,eval_arg,Int.cast_ofNat] at hh
  rw [← atC,← atC,← atC,den_eval hc] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  have hp : 0 < root.atC c := by linarith [(root_mem hc).1]
  unfold Support.N
  field_simp

end HawkingRadiation.Precision
