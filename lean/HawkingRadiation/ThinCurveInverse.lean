import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import HawkingRadiation.ThinCurveShape

/-! # Smooth charge parametrization at both ends of the shell -/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff

namespace HawkingRadiation.Thin

open HawkingRadiation.Support

def Y := Function.invFunOn q window
def X (c : ℝ) : ℝ := 1/H (Y c)

variable {c y : ℝ}

theorem Y_q (hy : y ∈ window) : Y (q y) = y := q_mono.injOn.leftInvOn_invFunOn hy

theorem Y_spec (hc : c ∈ Icc (0:ℝ) (1/4)) : Y c ∈ Icc alpha 1 ∧ q (Y c) = c := by
  have hh : ContinuousOn q (Icc alpha 1) :=
    fun _ hy => (dq (included hy)).continuousAt.continuousWithinAt
  have hs := intermediate_value_Icc alpha_bounds.2.le hh
  rw [q_alpha,q_one] at hs
  obtain ⟨y,hy,rfl⟩ := hs hc
  rw [Y_q (included hy)]
  exact ⟨hy,rfl⟩

theorem Y_mem (hc : c ∈ Icc (0:ℝ) (1/4)) : Y c ∈ window := included (Y_spec hc).1

theorem Y_pos (hc : c ∈ Icc (0:ℝ) (1/4)) : 0 < Y c :=
  alpha_pos.trans_le (Y_spec hc).1.1

theorem Y_left : Y 0 = alpha := by
  rw [← q_alpha]
  exact Y_q (included (left_mem_Icc.mpr alpha_bounds.2.le))

theorem Y_right : Y (1/4) = 1 := by
  rw [← q_one]
  exact Y_q (included (right_mem_Icc.mpr alpha_bounds.2.le))

theorem X_left : X 0 = 5/mass := by
  rw [X,Y_left,H_alpha,div_div_eq_mul_div,one_mul]

theorem X_right : X (1/4) = 5/2 := by norm_num [X,Y_right,H]

theorem X_mem (hc : c ∈ Icc (0:ℝ) (1/4)) : X c ∈ Ioo (23/10:ℝ) (29/10) := by
  have hh := H_bounds (Y_mem hc)
  have hp := H_pos (Y_mem hc)
  rw [X,mem_Ioo,lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> linarith only [hh.1,hh.2]

theorem X_pos (hc : c ∈ Icc (0:ℝ) (1/4)) : 0 < X c :=
  one_div_pos.mpr (H_pos (Y_mem hc))

theorem D_eq (hc : c ∈ Icc (0:ℝ) (1/4)) : D (X c) c = Y c*v (Y c) := by
  have he := slope_q (Y_mem hc)
  rw [(Y_spec hc).2] at he
  exact he

theorem D_pos (hc : c ∈ Icc (0:ℝ) (1/4)) : 0 < D (X c) c := by
  rw [D_eq hc]
  exact mul_pos (Y_pos hc) (v_pos (Y_mem hc))

theorem N_eq (hc : c ∈ Icc (0:ℝ) (1/4)) : N (X c) c = Y c*h (Y c)/H (Y c) := by
  have he := slope_H (Y_mem hc)
  rw [(Y_spec hc).2] at he
  exact he

theorem Y_regular (hc : c ∈ Icc (0:ℝ) (1/4)) :
    ContDiffAt ℝ ∞ Y c ∧ HasDerivAt Y (v (Y c))⁻¹ c := by
  have hy := Y_mem hc
  have hi := (Y_spec hc).1
  have hs : ∀ᶠ u in 𝓝 (Y c), Y (q u) = u := by
    filter_upwards [Ioo_mem_nhds (inside hi).1 (inside hi).2] with u hu
    exact Y_q (Ioo_subset_Icc_self hu)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hd := (q_smooth hy).hasStrictDerivAt hn
  rw [(dq hy).deriv] at hd
  have hv := (v_pos hy).ne'
  have ht := hd.hasStrictFDerivAt_equiv hv
  have h₁ := ((q_smooth hy).to_localInverse ht.hasFDerivAt hn).congr_of_eventuallyEq
    (ht.localInverse_unique hs)
  have h₂ := (hd.to_local_left_inverse hv hs).hasDerivAt
  rw [(Y_spec hc).2] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem X_smooth : ContDiffOn ℝ ∞ X (Icc (0:ℝ) (1/4)) := by
  intro c hc
  have hh : ContDiff ℝ ∞ H := by unfold H; fun_prop
  have he := hh.contDiffAt.comp c (Y_regular hc).1
  exact (contDiffAt_const.div he (H_pos (Y_mem hc)).ne').contDiffWithinAt

theorem dX_at (hc : c ∈ Icc (0:ℝ) (1/4)) :
    HasDerivAt X (-(X c * N (X c) c / D (X c) c)) c := by
  have hh := H_pos (Y_mem hc)
  have hd := (dH (Y c)).scomp c (Y_regular hc).2
  have hy := Y_pos hc
  have hv := v_pos (Y_mem hc)
  refine ((hasDerivAt_const c (1:ℝ)).fun_div hd hh.ne').congr_deriv ?_
  rw [D_eq hc,N_eq hc,X]
  simp only [Function.comp_apply,smul_eq_mul]
  field_simp
  ring

theorem dX (hc : c ∈ Icc (0:ℝ) (1/4)) :
    HasDerivWithinAt X (-(X c * N (X c) c / D (X c) c)) (Icc (0:ℝ) (1/4)) c :=
  (dX_at hc).hasDerivWithinAt

end HawkingRadiation.Thin
