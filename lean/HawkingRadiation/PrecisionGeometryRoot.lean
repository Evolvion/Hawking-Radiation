import HawkingRadiation.PrecisionGeometryData

/-! # Kernel checks for the stationary root approximation -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision
open Poly

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem resR_checked : small resR 19 = true := by decide +kernel

theorem root_checked : bounded (root - (⟨1,[26]⟩ : Poly)) 3 10 = true := by decide +kernel

variable {c : ℝ}

theorem root_mem (hc : c ∈ Icc (0:ℝ) (1/4)) :
    root.atC c ∈ Icc (23/10:ℝ) (29/10) := by
  have hh := bounded_spec root_checked (by decide) (normalize hc)
  rw [eval_sub, show (⟨1,[26]⟩ : Poly).eval (8*c-1) = 26/10 by
    norm_num [eval,horner],← atC] at hh
  norm_num at hh
  constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem root_residual (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |(root.atC c)^2 * Support.R center (root.atC c) c| ≤ 1/10^19 := by
  have hh := small_spec resR_checked (normalize hc)
  simp only [resR,eval_add,eval_sub,eval_mul,eval_C,eval_arg,eval_l0,Int.cast_ofNat,Int.cast_neg] at hh
  rw [← atC] at hh
  refine le_trans (le_of_eq ?_) hh
  congr 1
  have hp : 0 < root.atC c := by linarith [(root_mem hc).1]
  unfold Support.R
  field_simp

end HawkingRadiation.Precision
