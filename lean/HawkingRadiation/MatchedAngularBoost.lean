import HawkingRadiation.MatchedAngularInside

/-! # A fixed core interval supplies the angular eigenvalue -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}
variable (h : Profile e α β b δ μ)
include h

variable {X : Mode e Λ w} (c : Ray X b L R)
include c

theorem boost (hΛ : 0 ≤ Λ) (hs : w^2 ≤ cutoff α β b*Λ) :
    α*Λ*X.u (3/2) ≤ 4*X.q (2*b) := by
  have ha := h.positive
  have hb : (2:ℝ) ≤ 2*b := by linarith [h.radius]
  have hi : (3/2:ℝ) ∈ Icc L (2*b) := ⟨by linarith [c.near.2],by linarith⟩
  have hp := inside c hi
  have ht := monotone c (hi.1.trans hi.2)
  have hm : MonotoneOn (fun r => X.q r-r*(α*Λ*X.u (3/2)/2)) (Icc (3/2) 2) := by
    refine Transfer.mono_of_deriv (convex_Icc _ _) ?_
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hg := (e.speed_bounds hr').1
    have hh := ht.1 hi ⟨hi.1.trans hr.1,hr.2.trans hb⟩ hr.1
    have hf := mul_le_mul_of_nonneg_right (core_floor h (r := r)
      ⟨by linarith [hr.1],hr.2⟩) hΛ
    rw [centrifugal,div_mul_eq_mul_div (e.A r*e.g r),
      le_div_iff₀ (pow_pos (zero_lt_one.trans hr') 2)] at hf
    have hw := hs.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hΛ)
    have hα := h.floor.trans (e.lapse_mono (mem_Ici.mpr le_rfl) hr'.le hr'.le)
    have hu : α*Λ/2 ≤ e.A r*Λ-w^2*r^2/e.g r := by
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hα hΛ)
        (by norm_num : (0:ℝ) ≤ 2)) ?_
      rw [le_sub_comm,div_le_iff₀ hg]
      linarith only [hf,mul_le_mul_of_nonneg_right hw (sq_nonneg r)]
    refine ⟨_,(X.dq r hr').fun_sub ((hasDerivAt_id' r).mul_const (α*Λ*X.u (3/2)/2)),?_⟩
    rw [one_mul,sub_nonneg,mul_div_right_comm]
    exact mul_le_mul hu hh (zero_le_one.trans hp.1) (le_trans (by positivity) hu)
  have hh := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hu := ht.2 (show (2:ℝ) ∈ Icc L (2*b) from ⟨by linarith [c.near.2],hb⟩)
    (right_mem_Icc.mpr (hi.1.trans hi.2)) hb
  linarith only [hh,hu,hp.2]

end Barrier
end HawkingRadiation.Matched
