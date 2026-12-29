import HawkingRadiation.MatchedAngularTail

/-! # The inner cut and a uniform barrier through the matter region -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}
variable (h : Profile e α β b δ μ)
include h

theorem core_eq (hr : r ∈ Icc (1:ℝ) 2) :
    r^2*e.g r = e.A 1*((r-1+δ)*(r-1)) := by
  have hp := zero_lt_one.trans_le hr.1
  rw [Exterior.g,(h.core r hr).1,(h.core r hr).2,Layer.RN]
  field_simp
  ring

theorem centrifugal_eq (hr : r ∈ Icc (1:ℝ) 2) :
    centrifugal e r = e.A 1^2 * ((r-1)*(r-1+δ))/r^4 := by
  have hp := zero_lt_one.trans_le hr.1
  rw [centrifugal,(h.core r hr).2,show e.g r = e.A 1*((r-1+δ)*(r-1))/r^2 by
    rw [← core_eq h hr]; field_simp]
  field_simp

theorem up (hr : r ∈ Ioc (1:ℝ) (5/4)) :
    ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 ≤ d := by
  have hp := zero_lt_one.trans hr.1
  let d := e.A 1^2*((2-r)*2*(r-1)+(4-3*r)*δ)/r^5
  have hd : HasDerivAt (fun s => e.A 1^2*((s-1)*(s-1+δ))/s^4) d r := by
    have hi := (hasDerivAt_id' r).sub_const 1
    refine (((hi.fun_mul (hi.add_const δ)).const_mul (e.A 1^2)).fun_div
      ((hasDerivAt_id' r).fun_pow 4) (by positivity)).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioo_mem_nhds hr.1 (show r < 2 by linarith [hr.2])] with s hs
    exact centrifugal_eq h (Ioo_subset_Icc_self hs)
  · have hδ := h.charge.1
    have h₂ : 0 < 2-r := by linarith [hr.2]
    have h₃ : 0 < 4-3*r := by linarith [hr.2]
    have h₄ := sub_pos.mpr hr.1
    unfold d
    positivity

theorem core_floor (hr : r ∈ Icc (5/4:ℝ) 2) : α^2/100 ≤ centrifugal e r := by
  have hp : 0 < r := by linarith [hr.1]
  have h₁ : 1/r ≤ 4/5 := (div_le_iff₀ hp).mpr (by linarith [hr.1])
  have h₂ : (1-δ)/r ≤ 4/5 := (div_le_iff₀ hp).mpr (by linarith [hr.1,h.charge.1])
  have hf : 1/25 ≤ Layer.RN δ r := by
    rw [Layer.RN]
    exact le_trans (by norm_num) (mul_le_mul (show 1/5 ≤ 1-1/r by linarith)
      (show 1/5 ≤ 1-(1-δ)/r by linarith) (by norm_num) (by linarith))
  have hi := h.core r ⟨by linarith [hr.1],hr.2⟩
  rw [centrifugal,Exterior.g,hi.1,hi.2,← mul_assoc,← sq]
  refine le_trans ?_ (div_le_div₀ (by positivity) (mul_le_mul
    (pow_le_pow_left₀ h.positive.le h.floor 2) hf (by norm_num) (sq_nonneg _))
    (by positivity : 0 < r^2) (pow_le_pow_left₀ hp.le hr.2 2))
  exact le_of_eq (by ring)

theorem matter_floor (hr : r ∈ Icc (2:ℝ) (2*b)) : β ≤ e.A r*e.g r := by
  rcases le_total r b with hh|hh
  · exact h.middle r ⟨hr.1,hh⟩
  have he := h.middle b ⟨by linarith [h.radius],le_rfl⟩
  rw [(h.tail b le_rfl).2,speed_eq h le_rfl] at he
  rw [(h.tail r hh).2,speed_eq h hh]
  exact he.trans (by have := h.mass_pos; have := h.radius_pos; gcongr)

theorem middle (hr : r ∈ Icc (5/4:ℝ) (2*b)) : cutoff α β b ≤ centrifugal e r := by
  rcases le_total r 2 with hh|hh
  · exact (min_le_left _ _).trans ((div_le_div_of_nonneg_left (sq_nonneg α)
      (by norm_num) (by norm_num)).trans (core_floor h ⟨hr.1,hh⟩))
  refine (min_le_right _ _).trans ?_
  have hp : 0 < r := by linarith
  have hf := matter_floor h ⟨hh,hr.2⟩
  exact div_le_div₀ (h.lower.le.trans hf) hf (by positivity)
    ((pow_le_pow_left₀ hp.le hr.2 2).trans (by nlinarith [sq_nonneg b]))

theorem cuts (hw : 0 < w) (hΛ : 0 ≤ Λ) (hs : w^2 ≤ cutoff α β b*Λ) :
    ∃ L R, Cuts e b Λ w L R := by
  have hc : ContinuousOn (fun r => centrifugal e r*Λ) (Icc 1 (5/4)) := by
    have ha := e.cA.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    have hf := e.cf.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    exact ((ha.mul (ha.mul hf)).div (continuousOn_id.pow 2)
      (fun r hr => (pow_pos (zero_lt_one.trans_le hr.1) _).ne')).mul_const _
  have hm (r : ℝ) (hr : r ∈ Icc (5/4:ℝ) (2*b)) : w^2 ≤ centrifugal e r*Λ :=
    hs.trans (mul_le_mul_of_nonneg_right (middle h hr) hΛ)
  have he : centrifugal e 1*Λ = 0 := by simp [centrifugal,Exterior.g,e.horizon]
  obtain ⟨L,hL,hLe⟩ := intermediate_value_Icc (by norm_num) hc
    (show w^2 ∈ Icc (centrifugal e 1*Λ) (centrifugal e (5/4)*Λ) from
      ⟨he.trans_le (sq_nonneg _),hm _ ⟨le_rfl,by linarith [h.radius]⟩⟩)
  have hL₀ : 1 < L := hL.1.lt_of_ne (by
    rintro rfl
    exact (sq_pos_of_pos hw).ne (he.symm.trans hLe))
  obtain ⟨R,hR,hRe,ho⟩ := right_cut h hw hΛ hs
  refine ⟨L,R,⟨hL₀,hL.2⟩,hR,hLe,hRe,fun _ hr => up h ⟨hr.1,hr.2.trans hL.2⟩,
    fun _ hr => vac_deriv h (hR.trans hr) hΛ,
    fun _ hr => le_trans (by positivity) (vac_lower h (hR.trans hr) hΛ),?_,ho⟩
  intro r hr
  rcases le_total (5/4) r with hh|hh
  · exact hm r ⟨hh,hr.2⟩
  have ht : MonotoneOn (centrifugal e) (Ioc 1 (5/4)) :=
    Transfer.mono_of_deriv (convex_Ioc _ _) fun _ hx => up h hx
  exact hLe.ge.trans (mul_le_mul_of_nonneg_right
    (ht ⟨hL₀,hL.2⟩ ⟨hL₀.trans_le hr.1,hh⟩ hr.1) hΛ)

end Barrier
end HawkingRadiation.Matched
