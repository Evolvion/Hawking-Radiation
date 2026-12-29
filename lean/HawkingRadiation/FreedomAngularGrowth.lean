import HawkingRadiation.FreedomAngularTurning
import HawkingRadiation.ChargedAngularEuler

/-!
# Angular growth unaffected by the horizon data

A fixed part of the forbidden region grows the momentum by a factor
of the angular eigenvalue. The outer Euler estimate runs from radius 6
only. No lower bound on the lapse at the physical horizon enters.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom
open Angular Charged.Euler

namespace Barrier

variable {e : Exterior} {α μ Λ w L R : ℝ} {X : Mode e Λ w}
variable (h : Barrier e α μ) (c : Column X L R)
include h c

theorem boost (hΛ : 2 ≤ Λ) (hs : w^2 ≤ α^2/10000*Λ) : α*Λ ≤ 2*X.q 6 := by
  have ha := h.positive
  have ht : 0 ≤ Λ := by linarith
  have hm : MonotoneOn (fun r => X.q r - r*(α*Λ/2)) (Icc 3 4) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hh : 1 < r := by linarith [hr.1]
    have hg := (e.speed_bounds hh).1
    have hi := c.inside (r := r) ⟨by linarith [hr.1,c.cap],by linarith [hr.2]⟩
    have hd := h.middle r ⟨by linarith [hr.1],by linarith [hr.2]⟩
    have he := mul_le_mul_of_nonneg_right hd.2 ht
    rw [centrifugal,div_mul_eq_mul_div (e.A r*e.g r),
      le_div_iff₀ (pow_pos (zero_lt_one.trans hh) 2)] at he
    have hu : α*Λ/2 ≤ e.A r*Λ-w^2*r^2/e.g r := by
      refine le_trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd.1 ht)
        (by norm_num : (0:ℝ) ≤ 2)) ?_
      rw [le_sub_comm,div_le_iff₀ hg]
      linarith only [he,mul_le_mul_of_nonneg_right hs (sq_nonneg r),
        mul_nonneg (sq_nonneg w) (sq_nonneg r)]
    refine ⟨_,(X.dq r hh).fun_sub ((hasDerivAt_id' r).mul_const (α*Λ/2)),?_⟩
    rw [one_mul,sub_nonneg]
    exact hu.trans (le_mul_of_one_le_right (le_trans (by positivity) hu) hi.1)
  have he := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hi := c.inside (r := 3) ⟨by linarith [c.cap], by norm_num⟩
  have hu := c.inner_mono.2 (show (4:ℝ) ∈ Icc L 6 from ⟨by linarith [c.cap],by norm_num⟩)
    (show (6:ℝ) ∈ Icc L 6 from ⟨by linarith [c.cap],le_rfl⟩) (by norm_num)
  linarith only [he,hi.2,hu]

theorem outgoing : MonotoneOn X.p (Icc 6 R) ∧ X.q 6 ≤ 6*X.p 6 := by
  have hh := c.inside (r := 6) ⟨by linarith [c.cap],le_rfl⟩
  have he := mul_le_mul_of_nonneg_right (h.half_speed le_rfl) (zero_le_one.trans hh.1)
  have hy : 0 < X.y 6 := by unfold Mode.y; linarith [hh.1]
  have hp : 0 ≤ X.p 6 := by unfold Mode.p; linarith [hh.1,hh.2]
  constructor
  · refine (cooperative (by linarith [c.far] : (6:ℝ) ≤ R) hy hp ?_).2
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hg := (e.speed_bounds hr').1
    exact ⟨1/e.g r,(potential e Λ r-w^2)/e.g r,by positivity,
      div_nonneg (sub_nonneg.mpr (c.outer _ hr)) hg.le,
      (X.dy hr').congr_deriv (by ring),X.dp hr'⟩
  · unfold Mode.p
    linarith only [he,hh.1]

theorem outer {s : ℝ} (hs : 6 ≤ s) (hw : 0 < w) (hΛ : 2 ≤ Λ)
    (hs' : 8*w*s ≤ 1) : X.q 6 ≤ 576*X.p s/s := by
  have hi := c.inside (r := 6) ⟨by linarith [c.cap],le_rfl⟩
  have h₀ := zero_lt_one.trans_le hi.1
  have hu (r : ℝ) (hr : r ∈ Icc 6 s) : 8*w*r ≤ 1 :=
    (mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 8*w)).trans hs'
  have hf (r : ℝ) (hr : r ∈ Icc 6 s) :=
    bounds (show 0 < r by linarith [hr.1])
      (show 8*w ≤ r by
        linarith only [hr.1,hu r hr,mul_le_mul_of_nonneg_left hr.1 hw.le])
      (hu r hr) hw
  have hg (r : ℝ) (hr : r ∈ Icc 6 s) :
      w^2*r^2/e.g r ≤ 16*w^2*(r^2+1/r^2) := by
    have hp := h.half_speed hr.1
    rw [div_le_iff₀ (by linarith : 0 < e.g r)]
    linarith only [mul_le_mul_of_nonneg_left hp
      (show 0 ≤ 16*w^2*(r^2+1/r^2) by positivity),
      mul_nonneg (sq_nonneg w) (sq_nonneg r),
      mul_nonneg (sq_nonneg w) (show 0 ≤ 1/r^2 by positivity)]
  have hm : MonotoneOn X.u (Icc 6 s) ∧ MonotoneOn X.q (Icc 6 s) := by
    refine cooperative hs h₀ hi.2 ?_
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hp := (e.speed_bounds hr').1
    refine ⟨1/(r^2*e.g r), e.A r*Λ-w^2*r^2/e.g r, by positivity, ?_,
      (X.du r hr').congr_deriv (by ring), X.dq r hr'⟩
    rw [(h.tail _ hr.1).2,one_mul]
    linarith only [hΛ,hg r hr,(hf r hr).2.2]
  have hp (r : ℝ) (hr : r ∈ Icc 6 s) : 0 < X.u r ∧ 0 ≤ X.q r :=
    ⟨h₀.trans_le (hm.1 (left_mem_Icc.mpr hs) hr hr.1),
      hi.2.trans (hm.2 (left_mem_Icc.mpr hs) hr hr.1)⟩
  have hj : MonotoneOn (score X.u X.q 1 w) (Icc 6 s) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hr₀ := zero_lt_one.trans hr'
    have h₁ := hp r hr
    have h₂ := hf r hr
    have hv := (e.speed_bounds hr').1
    refine dscore hr₀ (sub_add_cancel r 1) ⟨by linarith [h₂.1],h₂.2.1⟩
      h₁.1.le h₁.2 (X.du r hr') (X.dq r hr') ?_ ?_
    · exact div_le_div_of_nonneg_left h₁.2 (by positivity)
        (mul_le_of_le_one_right (sq_nonneg _)
          ((e.speed_bounds hr').2.1.trans (e.f_lt_one hr'.le).le))
    · rw [(h.tail _ hr.1).2,one_mul]
      exact mul_le_mul_of_nonneg_right (by linarith only [hΛ,hg r hr]) h₁.1.le
  have h₁ := left_mem_Icc.mpr hs
  have h₂ := right_mem_Icc.mpr hs
  have h₃ := hp s h₂
  have hs₀ : 0 < s := by linarith
  have hh := hj h₁ h₂ hs
  simp only [score,value,sub_add_cancel] at hh
  have hb : X.q 6/36 ≤ 2*X.u 6/6 + X.q 6/6^2 := by linarith only [hi.1]
  have hc : 2*X.u s/s + X.q s/s^2 ≤ 4*X.p s/s := by
    unfold Mode.p
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (h.half_speed hs)
      (mul_nonneg h₃.1.le hs₀.le),h₃.2]
  have hd := mul_le_mul_of_nonneg_right (hf 6 h₁).1
    ((div_nonneg hi.2 (by norm_num : (0:ℝ) ≤ 36)).trans hb)
  have he := mul_le_mul_of_nonneg_right (hf s h₂).2.1
    (add_nonneg (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h₃.1.le) hs₀.le)
      (div_nonneg h₃.2 (sq_nonneg s)))
  simp only [div_eq_mul_inv _ s] at hc hh he ⊢
  linarith only [hb,hc,hd,he,hh]

theorem growth (hw : 0 < w) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ α^2/10000*Λ) :
    α*Λ ≤ 9216*w*X.p R := by
  have hh := h.boost c hΛ hs
  have ho := h.outgoing c
  have h₆ : 6 ≤ R := by linarith [c.far]
  have hR := right_mem_Icc.mpr h₆
  let s := 1/(8*w)
  rcases le_total s 6 with hu|hu
  · have hi := ho.1 (left_mem_Icc.mpr h₆) hR h₆
    have hp : 0 ≤ X.p R := by linarith [ho.2,mul_nonneg h.positive.le (by linarith : 0 ≤ Λ)]
    unfold s at hu
    rw [div_le_iff₀ (by positivity)] at hu
    linarith only [hh,ho.2,hi,hp,mul_le_mul_of_nonneg_right hu hp]
  have ht : s ≤ R := by
    have hv := (h.tail_bounds h₆ (by linarith : 0 ≤ Λ)).1
    have hp : 0 < R := by linarith
    rw [c.at_right,div_le_iff₀ (by positivity)] at hv
    unfold s
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hv,hΛ]
  have hv := h.outer c hu hw hΛ (by unfold s; field_simp; exact le_rfl)
  have he := ho.1 ⟨hu,ht⟩ hR ht
  unfold s at hv
  rw [div_div_eq_mul_div,div_one] at hv
  linarith only [hh,hv,mul_le_mul_of_nonneg_left he hw.le]

end Barrier

end HawkingRadiation.Freedom
