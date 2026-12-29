import HawkingRadiation.MatchedAngularRay

/-! # The inverse temperature-frequency factor in the charged core -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

open Charged.Euler

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}
variable (h : Profile e α β b δ μ)
include h

/-- In the charged radial variable x the inner momentum coefficient is
x(x−δ). Start beyond 2δ to keep it between x²/2 and x². -/
theorem core_system {X : Mode e Λ w} (hr : r ∈ Ioc (1:ℝ) (5/4))
    (hδ : 2*δ ≤ r-1+δ) (hΛ : 2 ≤ Λ) :
    ∃ D E : ℝ, 0 < D ∧ D ≤ (r-1+δ)^2 ∧
      2-16*(w/e.A 1)^2*((r-1+δ)^2+1/(r-1+δ)^2) ≤ E ∧
      HasDerivAt X.u (X.q r/e.A 1/D) r ∧
      HasDerivAt (fun s => X.q s/e.A 1) (E*X.u r) r := by
  let x := r-1+δ
  let D := x*(r-1)
  have hp := zero_lt_one.trans hr.1
  have ha := e.A_pos (r := 1) le_rfl
  have hx : 0 < x := by unfold x; linarith [hr.1,h.charge.1]
  have hD : 0 < D := mul_pos hx (sub_pos.mpr hr.1)
  have he : r^2*e.g r = e.A 1*D := core_eq h ⟨hr.1.le,by linarith [hr.2]⟩
  refine ⟨D,Λ-(w/e.A 1)^2*r^4/D,hD,?_,?_,?_,?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h.charge.1.le) hx.le
  · have hi : x^2 ≤ 2*D := by
      unfold D
      linarith only [mul_le_mul_of_nonneg_left (show x ≤ 2*(r-1) by unfold x; linarith) hx.le]
    have hj : r^4 ≤ 4 := (pow_le_pow_left₀ hp.le hr.2 4).trans (by norm_num)
    have ht : r^4/D ≤ 8/x^2 := by
      rw [div_le_div_iff₀ hD (by positivity)]
      linarith only [mul_le_mul hj hi (sq_nonneg _) (by norm_num)]
    change 2-16*(w/e.A 1)^2*(x^2+1/x^2) ≤ _
    rw [mul_div_assoc]
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [hΛ,mul_le_mul_of_nonneg_left ht (sq_nonneg (w*(e.A 1)⁻¹)),
      mul_nonneg (sq_nonneg (w*(e.A 1)⁻¹)) (sq_nonneg x),
      mul_nonneg (sq_nonneg (w*(e.A 1)⁻¹)) (inv_nonneg.mpr (sq_nonneg x))]
  · rw [div_div,← he]
    exact X.du r hr.1
  · refine ((X.dq r hr.1).div_const (e.A 1)).congr_deriv ?_
    have hf : e.g r = e.A 1*D/r^2 := by rw [← he]; field_simp
    rw [(h.core r ⟨hr.1.le,by linarith [hr.2]⟩).2,hf]
    field_simp

variable {X : Mode e Λ w} (c : Ray X b L R)
include c

theorem enhancement (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    α ≤ 4224*(w+e.τ)*X.u (3/2) := by
  let d := foot e α w
  have ha := e.A_pos (r := 1) le_rfl
  have hα := h.positive
  have hτ := e.temperature.1
  have hi := (inside c (r := 3/2) ⟨by linarith [c.near.2],by linarith [h.radius]⟩).1
  have hd : 0 < d := by unfold d foot; positivity
  obtain ⟨hL,hf,hδ⟩ := entry c h hw hΛ
  change L-1+δ ≤ d at hL
  change 8*(w/e.A 1) ≤ d at hf
  suffices hh : 1/d ≤ 528*X.u (3/2) by
    unfold d foot at hh
    field_simp at hh
    linarith only [hh]
  rcases le_total (1/4) d with hu|hu
  · rw [div_le_iff₀ hd]
    linarith only [mul_le_mul hi hu (by norm_num) (by linarith)]
  let a := 1+d-δ
  let s := 1+1/4-δ
  have ha' : L ≤ a := by unfold a; linarith
  have hs : s ≤ 5/4 := by unfold s; linarith [h.charge.1]
  have has : a ≤ s := by unfold a s; linarith
  have hsb : s ≤ 2*b := by linarith [h.radius]
  have hq := inside c ⟨ha',has.trans hsb⟩
  have he : a-1+δ = d := by unfold a; ring
  have he' : s-1+δ = 1/4 := by unfold s; ring
  have ht := propagate (u := X.u) (q := fun t => X.q t/e.A 1) (d := δ)
    (div_pos hw ha) has (by rw [he]; exact hf) (by rw [he']; linarith)
    (zero_lt_one.trans_le hq.1) (div_nonneg hq.2 ha.le)
    (fun r hr => core_system h (X := X) ⟨c.near.1.trans_le (ha'.trans hr.1),hr.2.trans hs⟩
      (by change 8*δ ≤ d at hδ; linarith [hr.1,h.charge.1]) hΛ)
  have hv := ht.1
  rw [value,value,he,he'] at hv
  have hi' : 2/d ≤ 2*X.u a/d+X.q a/e.A 1/d^2 :=
    (div_le_div_of_nonneg_right (by linarith [hq.1]) hd.le).trans
      (le_add_of_nonneg_right (div_nonneg (div_nonneg hq.2 ha.le) (sq_nonneg _)))
  have hm := (monotone c (ha'.trans (has.trans hsb))).1 ⟨ha'.trans has,hsb⟩
    (show (3/2:ℝ) ∈ Icc L (2*b) from ⟨by linarith [c.near.2],by linarith [h.radius]⟩)
    (by linarith)
  have hj := core_step c h ⟨ha'.trans has,hs⟩
  have hu' := hi'.trans hv
  rw [show (2:ℝ)/d = 2*(1/d) by ring,
    show 2*X.u s/(1/4)+X.q s/e.A 1/(1/4)^2 = 8*X.u s+16*(X.q s/e.A 1) by ring] at hu'
  linarith only [hu',hm,hj]

end Barrier
end HawkingRadiation.Matched
