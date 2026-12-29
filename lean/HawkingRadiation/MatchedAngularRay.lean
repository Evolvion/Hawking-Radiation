import HawkingRadiation.MatchedAngularEuler
import HawkingRadiation.MatchedAngularCore

/-! # Radial monotonicity and the frequency-dependent starting radius -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}

structure Ray (X : Mode e Λ w) (b L R : ℝ) : Prop extends Cuts e b Λ w L R where
  start : X.u L = 1
  rest : X.q L = 0

variable {X : Mode e Λ w} (c : Ray X b L R)
include c

theorem monotone (hL : L ≤ 2*b) :
    MonotoneOn X.u (Icc L (2*b)) ∧ MonotoneOn X.q (Icc L (2*b)) := by
  refine cooperative hL (by rw [c.start]; norm_num) (by rw [c.rest]) ?_
  intro r hr
  have hp := c.near.1.trans_le hr.1
  have hg := (e.speed_bounds hp).1
  refine ⟨1/(r^2*e.g r),e.A r*Λ-w^2*r^2/e.g r,by positivity,?_,
    (X.du r hp).congr_deriv (by ring),X.dq r hp⟩
  have he := c.inner r hr
  rw [centrifugal,div_mul_eq_mul_div,le_div_iff₀ (pow_pos (zero_lt_one.trans hp) _)] at he
  rw [sub_nonneg,div_le_iff₀ hg]
  linarith only [he]

theorem inside (hr : r ∈ Icc L (2*b)) : 1 ≤ X.u r ∧ 0 ≤ X.q r := by
  have hL := hr.1.trans hr.2
  have ha := left_mem_Icc.mpr hL
  exact ⟨c.start.ge.trans ((monotone c hL).1 ha hr hr.1),
    c.rest.ge.trans ((monotone c hL).2 ha hr hr.1)⟩

variable (h : Profile e α β b δ μ)
include h

theorem entry (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    L-1+δ ≤ foot e α w ∧ 8*(w/e.A 1) ≤ foot e α w ∧ 8*δ ≤ foot e α w := by
  have he := c.at_left
  rw [centrifugal_eq h ⟨c.near.1.le,by linarith [c.near.2]⟩,div_mul_eq_mul_div,
    div_eq_iff (pow_pos (zero_lt_one.trans c.near.1) 4).ne'] at he
  have hL : L^4 ≤ 4 :=
    (pow_le_pow_left₀ (zero_lt_one.trans c.near.1).le c.near.2 4).trans (by norm_num)
  have hd := h.charge.1
  have hl := sub_pos.mpr c.near.1
  have ha := e.A_pos (r := 1) le_rfl
  have hp := h.positive
  have hi : e.A 1*(L-1) ≤ 2*w := by
    apply le_of_sq_le_sq _ (by positivity)
    have hu := mul_le_mul
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := L-1) hd.le) hl.le)
      (show 1 ≤ Λ by linarith) zero_le_one (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hu (sq_nonneg (e.A 1)),he,
      mul_le_mul_of_nonneg_left hL (sq_nonneg w)]
  have hs : α*(L-1) ≤ 2*w := (mul_le_mul_of_nonneg_right h.floor hl.le).trans hi
  have ht := mul_le_mul_of_nonneg_right h.floor hd.le
  unfold foot
  rw [h.temperature]
  refine ⟨(le_div_iff₀ hp).mpr ?_,?_,(le_div_iff₀ hp).mpr ?_⟩
  · linarith only [hs,ht,hw,mul_pos hd ha]
  · rw [← mul_div_assoc]
    exact div_le_div₀ (by positivity) (by linarith only [mul_pos hd ha]) hp h.floor
  · linarith only [ht,hw]

/-- Through a fixed core interval, the momentum controls the field
at its right endpoint, even for arbitrarily small lapse. -/
theorem core_step (hr : r ∈ Icc L (5/4)) : X.q r/e.A 1 ≤ 16*X.u (3/2) := by
  have hr' : r ≤ 3/2 := by linarith [hr.2]
  have hR : 3/2 ≤ 2*b := by linarith [h.radius]
  have hp := (inside c ⟨hr.1,hr'.trans hR⟩).2
  have ha := e.A_pos (r := 1) le_rfl
  let m := X.q r/e.A 1/4
  have hm : 0 ≤ m := by unfold m; positivity
  have hs : MonotoneOn (fun s => X.u s-m*s) (Icc r (3/2)) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro s hs
    have hu := c.near.1.trans_le (hr.1.trans hs.1)
    have hg := (e.speed_bounds hu).1
    have ht := (monotone c (hr.1.trans (hr'.trans hR))).2 ⟨hr.1,hr'.trans hR⟩
      ⟨hr.1.trans hs.1,hs.2.trans hR⟩ hs.1
    have hv : e.g s ≤ e.A 1 := by
      rw [Exterior.g,(h.core s ⟨hu.le,by linarith [hs.2]⟩).2]
      exact mul_le_of_le_one_right ha.le (e.f_lt_one hu.le).le
    refine ⟨_,(X.du s hu).fun_sub ((hasDerivAt_id' s).const_mul m),?_⟩
    rw [mul_one,sub_nonneg]
    unfold m
    rw [div_div]
    refine div_le_div₀ (hp.trans ht) ht (by positivity) ?_
    rw [mul_comm (e.A 1)]
    exact mul_le_mul (by nlinarith [hs.2]) hv hg.le (by norm_num)
  have hh := hs (left_mem_Icc.mpr hr') (right_mem_Icc.mpr hr') hr'
  have hu := mul_le_mul_of_nonneg_left hr.2 hm
  have hv := (inside c ⟨hr.1,hr'.trans hR⟩).1
  unfold m at hu hh
  linarith only [hh,hu,hv]

end Barrier
end HawkingRadiation.Matched
