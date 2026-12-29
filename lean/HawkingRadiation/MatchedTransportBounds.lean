import HawkingRadiation.MatchedTransportStatic

/-! # A quadratic bound for transport of each real component -/

open Filter MeasureTheory Real Set
noncomputable section

namespace HawkingRadiation.Matched.Transport
open ReferenceWave Transfer

variable {e : Exterior} {α β b t δ μ k r : ℝ}
    (q : Wave (thermal e t) k (Ioi t)) (h : Profile e α β b δ μ)
    (hs : e.τ = 4*π*t) (hk : 0 < k)
    (hq : ∀ r, 12 ≤ r → q.energy (t*r) ≤ 1)

include h

theorem travel_size (hr : r ∈ Icc (12:ℝ) (cut b)) :
    r^2*lead e.g r ≤ cut b/β := by
  have hp : 0 < r := by linarith [hr.1]
  have hb := h.lower
  have hl := (h.travel_controlled (by linarith [hr.1] : 2 ≤ r)).2
  exact (mul_le_mul_of_nonneg_left hl.2 (sq_nonneg _)).trans
    ((show r^2 * (1/(β*r)) = r/β by field_simp).le.trans
      (div_le_div_of_nonneg_right hr.2 hb.le))

omit h in
theorem components (r : ℝ) (hb : q.energy (t*r) ≤ 1) :
    |q.u (t*r)| ≤ 1 ∧ |q.v (t*r)| ≤ 1 := by
  unfold Wave.energy at hb
  constructor <;> apply abs_le_of_sq_le_sq _ zero_le_one
  · linarith only [hb,sq_nonneg (q.v (t*r))]
  linarith only [hb,sq_nonneg (q.u (t*r))]

include hq

theorem slope_bound (hr : r ∈ Icc (12:ℝ) (cut b)) :
    ‖slope q r‖ ≤ k^2*t^2*(cut b/β^2) := by
  have hl := (h.travel_controlled (by linarith [hr.1] : 2 ≤ r)).2.1
  have hg := h.travel_floor (by linarith [hr.1] : 2 ≤ r)
  have hg' := h.lower.trans_le hg
  have hb := h.lower
  have hc := (components q r (hq r hr.1)).1
  rw [slope,Real.norm_eq_abs,abs_mul,abs_neg,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) hc).trans ?_
  rw [mul_assoc (k^2*t^2),mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (div_le_div_of_nonneg_left (by positivity) hb hg).trans
    ((div_le_div_of_nonneg_right (travel_size h hr) hb.le).trans_eq (by rw [div_div,sq]))

include hs

theorem shift_change :
    |shifted q (cut b)-shifted q 12| ≤ k^2*t^2*(cut b)^2/β^2 := by
  have hd (x : ℝ) (hx : x ∈ Icc (12:ℝ) (cut b)) :
      HasDerivWithinAt (shifted q) (slope q x) (Icc (12:ℝ) (cut b)) x :=
    (dshifted q h hs (by linarith [hx.1])).hasDerivWithinAt
  have he := (convex_Icc 12 (cut b)).norm_image_sub_le_of_norm_hasDerivWithin_le hd
    (fun _ hx => slope_bound q h hq hx) (left_mem_Icc.mpr h.cut_ge) (right_mem_Icc.mpr h.cut_ge)
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h.cut_ge)] at he
  have hp := h.cut_pos
  have hb := h.lower
  exact he.trans ((mul_le_mul_of_nonneg_left (show cut b - 12 ≤ cut b by linarith)
    (by positivity)).trans_eq (by ring))

include hk

theorem shift_size (hc : k*t ≤ 1) (hr : r ∈ Icc (12:ℝ) (cut b)) :
    |shifted q r| ≤ 1+|cut b/β| := by
  have ht := h.time hs
  have hl := (h.travel_controlled (by linarith [hr.1] : 2 ≤ r)).2.1
  obtain ⟨hu,hv⟩ := components q r (hq r hr.1)
  unfold shifted
  refine (abs_add_le _ _).trans (add_le_add hu ?_)
  rw [abs_mul,abs_of_nonneg (by positivity)]
  refine (mul_le_of_le_one_right (by positivity) hv).trans ?_
  rw [show r^2*k*t*lead e.g r = r^2*lead e.g r*(k*t) by ring]
  exact (mul_le_of_le_one_right (by positivity) hc).trans
    ((travel_size h hr).trans (le_abs_self _))

theorem square_change (hc : k*t ≤ 1) :
    |shifted q (cut b)^2-shifted q 12^2| ≤
      k^2*t^2*(cut b)^2/β^2*(2*(1+|cut b/β|)) := by
  rw [sq_sub_sq,abs_mul,mul_comm]
  have hu := shift_size q h hs hk hq hc (right_mem_Icc.mpr h.cut_ge)
  have hv := shift_size q h hs hk hq hc (left_mem_Icc.mpr h.cut_ge)
  exact mul_le_mul (shift_change q h hs hq)
    ((abs_add_le _ _).trans (by linarith only [hu,hv])) (abs_nonneg _) (by positivity)

end HawkingRadiation.Matched.Transport
