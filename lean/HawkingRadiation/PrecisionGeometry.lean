import HawkingRadiation.PrecisionGeometrySlope
import HawkingRadiation.PrecisionThermal

/-! # Certified pointwise and endpoint estimates for the optimal geometry

One certified Planck moment suffices for all three enclosures. For the
stationary curve, both calibration primitives and both integrands
we obtain uniform absolute errors on the closed charge interval.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Precision
open Support

private theorem exp_gl :
    |exp (-0.01812765966885920623)-0.98203565800893767148| ≤ 1/10^20 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(-0.01812765966885920623:ℝ)| ≤ 1)
    (by decide : 0 < 12))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

private theorem exp_nl :
    |exp (-0.04262068308514135043)-0.95827481098171147447| ≤ 1/10^20 := by
  have h := abs_le.mp (exp_bound (by norm_num : |(-0.04262068308514135043:ℝ)| ≤ 1)
    (by decide : 0 < 12))
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [abs_le]
  constructor <;> linarith only [h.1,h.2]

variable {c : ℝ} (hm : Finite.meanA ∈ Icc 0.60991826737148412 0.60991826737148413)
include hm

theorem root_close (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |X lStar c-root.atC c| ≤ 1/10^16 :=
  (root_error lStar_mem hc).trans ((error_at_star hm).trans (by norm_num))

theorem g_close (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |1/D (X lStar c) c-8*gl.diff.atC c| ≤ 1/10^16 :=
  (g_error lStar_mem hc).trans ((error_at_star hm).trans (by norm_num))

theorem n_close (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |N (X lStar c) c/D (X lStar c) c-8*nl.diff.atC c| ≤ 1/10^16 :=
  (n_error lStar_mem hc).trans ((error_at_star hm).trans (by norm_num))

theorem G_close (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |G lStar c-gl.atC c| ≤ 1/10^16 :=
  (G_error lStar_mem hc).trans (by linarith only [error_at_star hm])

theorem T_close (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |K lStar c + lStar*G lStar c-nl.atC c| ≤ 1/10^16 :=
  (T_error lStar_mem hc).trans (by linarith only [error_at_star hm])

theorem AStar_close : |AStar-0.98203565800893767148| ≤ 11/10^18 := by
  have h := G_error lStar_mem (show (1/4:ℝ) ∈ Icc (0:ℝ) (1/4) by norm_num)
  rw [gl_right,abs_le] at h
  have hd : |G lStar (1/4)-0.01812765966885920623| ≤ 109/10^19 := by
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,error_at_star hm]
  exact (exp_neg_stable (by linarith [(abs_le.mp hd).1]) (by norm_num) hd exp_gl).trans
    (by norm_num)

theorem muStar_close : |muStar-1.91654962196342294894| ≤ 22/10^18 := by
  have h := T_error lStar_mem (show (1/4:ℝ) ∈ Icc (0:ℝ) (1/4) by norm_num)
  rw [nl_right,abs_le] at h
  have hd : |T lStar (1/4)-0.04262068308514135043| ≤ 109/10^19 := by
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2,error_at_star hm]
  have hv := abs_le.mp (exp_neg_stable (by linarith [(abs_le.mp hd).1]) (by norm_num) hd exp_nl)
  rw [muStar,mass,← neg_add',abs_le]
  change -(22/10^18:ℝ) ≤ 2*exp (-T lStar (1/4))-1.91654962196342294894 ∧
    2*exp (-T lStar (1/4))-1.91654962196342294894 ≤ 22/10^18
  constructor <;> linarith only [hv.1,hv.2]

theorem AStar_enclosure : AStar ∈ Icc 0.9820356580089375 0.9820356580089378 := by
  have h := abs_le.mp (AStar_close hm)
  constructor <;> linarith only [h.1,h.2]

theorem muStar_enclosure : muStar ∈ Icc 1.9165496219634224 1.9165496219634235 := by
  have h := abs_le.mp (muStar_close hm)
  constructor <;> linarith only [h.1,h.2]

omit hm

theorem lStar_interval : lStar ∈ Icc 0.60109686576183 0.60109686576184 :=
  lStar_enclosure Finite.meanA_interval

theorem AStar_interval : AStar ∈ Icc 0.9820356580089375 0.9820356580089378 :=
  AStar_enclosure Finite.meanA_interval

theorem muStar_interval : muStar ∈ Icc 1.9165496219634224 1.9165496219634235 :=
  muStar_enclosure Finite.meanA_interval

end HawkingRadiation.Precision
