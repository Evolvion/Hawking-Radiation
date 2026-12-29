import HawkingRadiation.ChargedLead

/-! # Exact static fields outside the charged cut -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged.Static
open ReferenceWave

def C := (11:ℝ)^3/3+2*11^2+6*11+4*log 11-1/11
def D := (11:ℝ)^2/6+2*11+6*log 11-4*(log 11+1)/11+1/(2*11^2)+C/11

def flux (r : ℝ) :=
  let y := r-1; -(y^3)/3-2*y^2-6*y-4*log y+1/y+C

def field (r : ℝ) :=
  let y := r-1; -(y^2)/6-2*y-6*log y+4*(log y+1)/y-1/(2*y^2)-C/y+D

variable {x r : ℝ}

theorem flux_zero : flux 12 = 0 := by norm_num [flux,C]
theorem field_zero : field 12 = 0 := by norm_num [field,D]

theorem flux_deriv (hx : 1 < x) :
    HasDerivAt flux (-(1*x^2)/Layer.RN 0 x) x := by
  have hp := sub_pos.mpr hx
  have h₀ := zero_lt_one.trans hx
  have hd := (hasDerivAt_id' x).sub_const 1
  have h₁ := ((hd.fun_pow 3).neg.div_const 3).fun_sub ((hd.fun_pow 2).const_mul 2)
  have h₂ := (h₁.fun_sub (hd.const_mul 6)).fun_sub ((hd.log hp.ne').const_mul 4)
  refine ((h₂.fun_add ((hasDerivAt_const x (1:ℝ)).fun_div hd hp.ne')).add_const C).congr_deriv ?_
  simp only [Layer.RN,sub_zero]
  field_simp
  ring

theorem field_deriv (hx : 1 < x) :
    HasDerivAt field (flux x/(x-1)^2) x := by
  have hp := sub_pos.mpr hx
  have hd := (hasDerivAt_id' x).sub_const 1
  have hl := hd.log hp.ne'
  have h₁ := (((hd.fun_pow 2).neg.div_const 6).fun_sub (hd.const_mul 2)).fun_sub (hl.const_mul 6)
  have h₂ := h₁.fun_add (((hl.add_const 1).const_mul 4).fun_div hd hp.ne')
  have h₃ := h₂.fun_sub ((hasDerivAt_const x (1:ℝ)).fun_div
    ((hd.fun_pow 2).const_mul 2) (by positivity))
  refine ((h₃.fun_sub ((hasDerivAt_const x C).fun_div hd hp.ne')).add_const D).congr_deriv ?_
  simp only [flux]
  field_simp
  ring

theorem speed_eq (hx : 1 < x) : Layer.RN 0 x = (x-1)^2/x^2 := by
  have hp := zero_lt_one.trans hx
  simp only [Layer.RN,sub_zero]
  field_simp

theorem flux_eq (hr : 12 ≤ r) : velocity0 1 r = flux r/r^2 := by
  have hp (x : ℝ) (hx : x ∈ uIcc 12 r) : 1 < x := by
    rw [uIcc_of_le hr] at hx
    linarith [hx.1]
  have hi : ContinuousOn (fun x : ℝ => -(1*x^2)/Layer.RN 0 x) (uIcc 12 r) := by
    intro x hx
    have hu := hp x hx
    have h₀ := zero_lt_one.trans hu
    have hg : 0 < Layer.RN 0 x := by rw [speed_eq hu]; have := sub_pos.mpr hu; positivity
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.div (by fun_prop) _ hg.ne'
    unfold Layer.RN
    fun_prop (disch := positivity)
  rw [velocity0,intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x hx =>
    flux_deriv (hp x hx)) hi.intervalIntegrable,flux_zero,sub_zero]

theorem field_eq (hr : 12 ≤ r) : field0 1 r = field r := by
  have hp (x : ℝ) (hx : x ∈ uIcc 12 r) : 1 < x := by
    rw [uIcc_of_le hr] at hx
    linarith [hx.1]
  have hi : ContinuousOn (fun x => flux x/(x-1)^2) (uIcc 12 r) := by
    intro x hx
    have := sub_pos.mpr (hp x hx)
    exact (ContinuousAt.div (flux_deriv (hp x hx)).continuousAt
      (by fun_prop) (by positivity)).continuousWithinAt
  have hh : (∫ x in (12:ℝ)..r, 1*velocity0 1 x/Layer.RN 0 x) =
      ∫ x in (12:ℝ)..r, flux x/(x-1)^2 := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hu := hp x hx
    have h₀ := zero_lt_one.trans hu
    have := sub_pos.mpr hu
    rw [uIcc_of_le hr] at hx
    simp only [one_mul,flux_eq hx.1,speed_eq hu]
    field_simp
  rw [field0,hh,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => field_deriv (hp x hx)) hi.intervalIntegrable,field_zero,sub_zero]

end HawkingRadiation.Charged.Static
