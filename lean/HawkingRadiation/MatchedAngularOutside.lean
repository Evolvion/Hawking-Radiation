import HawkingRadiation.MatchedAngularRay

/-! # The outgoing inverse-frequency estimate on the fixed vacuum tail -/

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

variable {X : Mode e Λ w} (c : Ray X b L R)
include c

theorem outgoing : MonotoneOn X.p (Icc (2*b) R) ∧ X.q (2*b) ≤ 2*b*X.p (2*b) := by
  let T := 2*b
  have hp : 1 < T := by unfold T; linarith [h.radius]
  have hi := inside c (r := T) ⟨by unfold T; linarith [c.near.2,h.radius],le_rfl⟩
  have ha := zero_lt_one.trans hp
  have hu := zero_lt_one.trans_le hi.1
  have hg := (e.speed_bounds hp).1
  have hy : 0 < X.y T := mul_pos ha hu
  have hq := hi.2
  have hv : 0 ≤ X.p T := add_nonneg (mul_nonneg hg.le hu.le) (div_nonneg hq ha.le)
  constructor
  · refine (cooperative c.far hy hv ?_).2
    intro r hr
    have hr' := hp.trans_le hr.1
    have he := (e.speed_bounds hr').1
    exact ⟨1/e.g r,(potential e Λ r-w^2)/e.g r,by positivity,
      div_nonneg (sub_nonneg.mpr (c.outer _ hr)) he.le,
      (X.dy hr').congr_deriv (by ring),X.dp hr'⟩
  · change X.q T ≤ T*X.p T
    rw [mul_comm,← div_le_iff₀ ha]
    exact le_add_of_nonneg_left (mul_nonneg hg.le hu.le)

theorem tail_step {s : ℝ} (hs : 2*b ≤ s) (hw : 0 < w) (hΛ : 2 ≤ Λ)
    (hs' : 8*w*s ≤ 1) : X.q (2*b) ≤ 16*(2*b)^2*(X.p s/s) := by
  have hb := h.radius_pos
  have hb' : (1:ℝ) < 2*b := by linarith [h.radius]
  have hs₀ : 0 < s := by linarith
  have hi := inside c (r := 2*b) ⟨by linarith [c.near.2,h.radius],le_rfl⟩
  have he := propagate (u := X.u) (q := X.q) (d := 1) hw hs
    (by rw [sub_add_cancel]; linarith [mul_le_mul_of_nonneg_left hs hw.le,
      mul_le_mul_of_nonneg_left hb'.le hw.le])
    (by rwa [sub_add_cancel]) (zero_lt_one.trans_le hi.1) hi.2 (by
      intro r hr
      have hr' := hb'.trans_le hr.1
      have hg := (e.speed_bounds hr').1
      have hf := half_speed h hr.1
      have hp := zero_lt_one.trans hr'
      rw [sub_add_cancel]
      refine ⟨r^2*e.g r, Λ-w^2*r^2/e.g r,by positivity,
        mul_le_of_le_one_right (sq_nonneg _) ((e.speed_bounds hr').2.1.trans
          (e.f_lt_one hr'.le).le),?_,X.du r hr',?_⟩
      · have hv : w^2*r^2/e.g r ≤ 16*w^2*(r^2+1/r^2) := by
          rw [div_le_iff₀ hg]
          linarith only [mul_le_mul_of_nonneg_left hf
            (show 0 ≤ 16*w^2*(r^2+1/r^2) by positivity),
            mul_nonneg (sq_nonneg w) (sq_nonneg r),
            mul_nonneg (sq_nonneg w) (show 0 ≤ 1/r^2 by positivity)]
        linarith only [hΛ,hv]
      · simpa only [(h.tail r (by linarith [hr.1])).2,one_mul] using X.dq r hr')
  have hv := he.1
  simp only [value,sub_add_cancel] at hv
  have ht : 2*X.u s/s+X.q s/s^2 ≤ 4*(X.p s/s) := by
    unfold Mode.p
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (half_speed h hs)
      (mul_nonneg he.2.1.le hs₀.le),he.2.2]
  have hu : 0 ≤ 2*X.u (2*b)/(2*b) :=
    div_nonneg (by linarith [hi.1]) (by positivity)
  have hh : X.q (2*b)/(2*b)^2 ≤ 16*(X.p s/s) := by linarith only [hu,hv,ht]
  rw [div_le_iff₀ (by positivity)] at hh
  linarith only [hh]

theorem frequency (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    X.q (2*b) ≤ 128*(2*b)^2*w*X.p R := by
  have hb := h.radius_pos
  have ho := outgoing h c
  have hR := right_mem_Icc.mpr c.far
  let s := 1/(8*w)
  rcases le_total s (2*b) with hu|hu
  · have hi := ho.1 (left_mem_Icc.mpr c.far) hR c.far
    have hh := ho.2.trans (mul_le_mul_of_nonneg_left hi (by positivity))
    have hj := (inside c (r := 2*b) ⟨by linarith [c.near.2,h.radius],le_rfl⟩).2.trans hh
    unfold s at hu
    rw [div_le_iff₀ (by positivity)] at hu
    linarith only [hh,hj,mul_le_mul_of_nonneg_right hu hj]
  have ht : s ≤ R := by
    have hv := vac_lower h c.far (by linarith : 0 ≤ Λ)
    have hp : 0 < R := by linarith [c.far]
    rw [c.at_right,div_le_iff₀ (by positivity)] at hv
    unfold s
    rw [div_le_iff₀ (by positivity)]
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hv,hΛ]
  have hv := tail_step h c hu hw hΛ (by unfold s; field_simp; exact le_rfl)
  have he := ho.1 ⟨hu,ht⟩ hR ht
  unfold s at hv
  rw [div_div_eq_mul_div,div_one] at hv
  linarith only [hv,mul_le_mul_of_nonneg_left he
    (by positivity : 0 ≤ (2*b)^2*w)]

end Barrier
end HawkingRadiation.Matched
