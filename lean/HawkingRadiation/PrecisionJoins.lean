import HawkingRadiation.PrecisionArc

/-! # Explicit optical coordinates on both sides of the layer -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

variable {r : ℝ}

theorem r0_eq : Stability.radius 0 = muStar * x 0 := xL.trans (mul_comm _ _)

theorem outer (hr : Stability.radius 0 ≤ r) : lead limitSpeed r = -log (1-muStar/r)/muStar := by
  have hr₀ := (Fixed.radius_mem left).1
  let F (x : ℝ) := log (1-muStar/x)/muStar
  have hm := muStar_pos
  have hd (x : ℝ) (hx : x ∈ Ici r) : HasDerivAt F (travel limitSpeed x) x := by
    have hu := hr.trans hx
    have h₀ : 4 < x := hr₀.trans_le hu
    have hp : muStar < x := by linarith [muStar_lt_two]
    have h₁ := hm.trans hp
    have h₂ : 0 < 1-muStar/x := sub_pos.mpr ((div_lt_one h₁).mpr hp)
    rw [travel,Fixed.reference_speed (by linarith), Fixed.g, Fixed.f,
      (Fixed.tail hu).1,(Fixed.tail hu).2.1,show Stability.frameM = muStar from rfl,one_mul]
    apply (((((hasDerivAt_const x muStar).fun_div (hasDerivAt_id' x) h₁.ne').const_sub 1).log
      h₂.ne').div_const muStar).congr_deriv
    field_simp
    ring
  have hf : Tendsto F atTop (𝓝 0) := by
    have hh := ((tendsto_const_nhds (x := muStar)).div_atTop
      (tendsto_id (α := ℝ))).const_sub 1
    rw [sub_zero] at hh
    simpa only [log_one,zero_div] using! (hh.log one_ne_zero).div_const muStar
  have hp (x : ℝ) (hx : x ∈ Ioi r) : 0 ≤ travel limitSpeed x :=
    (travel_pos ((by linarith : 2 ≤ r).trans hx.le)).le
  rw [lead,integral_Ioi_of_hasDerivAt_of_nonneg' hd hp hf,zero_sub,neg_div]


theorem z_zero : z 0 = -log (1-1/x 0) := by
  have hm := muStar_pos
  rw [z, outer le_rfl, mul_div_cancel₀ _ hm.ne',r0_eq,
    show muStar / (muStar * x 0) = 1 / x 0 by field_simp]

theorem inner_lead (h : 2 ≤ r) (hr : r ≤ Stability.radius (1/4)) :
    lead limitSpeed r = 1/AStar/(r-1)+bStar := by
  let F (u : ℝ) := -((1/AStar)/(u-1))
  have hd (u : ℝ) (hu : u ∈ Icc 2 r) : HasDerivAt F (travel limitSpeed u) u := by
    have hu' : 1 < u := by linarith [hu.1]
    have ha := AStar_pos
    have hp : 0 < u := by linarith
    have he := Fixed.core (hu.2.trans hr)
    rw [travel,Fixed.reference_speed hu.1,Fixed.g,Fixed.f,he.1,he.2.1,show Stability.frameA = AStar from rfl]
    refine (((hasDerivAt_const u (1/AStar)).fun_div ((hasDerivAt_id' u).sub_const 1)
      (sub_pos.mpr hu').ne').neg).congr_deriv ?_
    have hf := sub_pos.mpr hu'
    rw [show 1 - (2-1/u)/u = (u-1)^2/u^2 by field_simp; ring]
    field_simp
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => hd u (Ioo_subset_Icc_self hu))
    ((travel_between le_rfl).intervalIntegrable_of_Icc h)
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (travel_integrable (le_refl 2)) h] at hi
  change lead limitSpeed 2 - lead limitSpeed r = _ at hi
  rw [← InnerEnd.shift] at hi
  norm_num [F] at hi ⊢
  linarith only [hi]

theorem inner_coordinate (h : r ≤ Stability.radius (1/4)) :
    coordinate r = 1/AStar/(r-1)+bStar := by
  rcases le_total r 2 with hr | hr
  · exact coordinate_left hr
  · exact (coordinate_right hr).trans (inner_lead hr h)

theorem shift_eval : bStar = z (1/4)/muStar-1/AStar/(2*x (1/4)-1) := by
  rw [z,mul_div_cancel_left₀ _ muStar_pos.ne',inner_lead (radius_pos right).le le_rfl,xR,
    mul_comm (x _)]
  ring

end HawkingRadiation.Precision.Harmonic
