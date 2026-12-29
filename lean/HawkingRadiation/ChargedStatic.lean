import HawkingRadiation.ChargedStaticOuter

/-! # The joint static constant of the charged benchmark -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open ReferenceWave

namespace Static

theorem inner : staticPart (Inner.density0 1 0 1) 1 4 12 = 10 := by
  let F (x : ℝ) := -12/x-2/x^2
  have hd (x : ℝ) (hx : x ∈ Ici (1:ℝ)) :
      HasDerivAt F (Inner.density0 1 0 1 x-12/x) x := by
    have hp := zero_lt_one.trans_le (mem_Ici.mp hx)
    have h := hasDerivAt_id' x
    refine (((hasDerivAt_const _ (-12:ℝ)).fun_div h hp.ne').fun_sub
      ((hasDerivAt_const _ (2:ℝ)).fun_div (h.fun_pow 2) (by positivity))).congr_deriv ?_
    unfold Inner.density0 Inner.radial0
    field_simp
    ring
  have hh (x : ℝ) (hx : x ∈ Ioi (1:ℝ)) : 0 ≤ Inner.density0 1 0 1 x - 12/x := by
    have hp : 0 < x := zero_lt_one.trans hx
    rw [show Inner.density0 1 0 1 x - 12/x = 12/x^2+4/x^3 by
      unfold Inner.density0 Inner.radial0; field_simp; ring]
    positivity
  have ht : Tendsto F atTop (𝓝 0) := by
    have h₁ := tendsto_inv_atTop_zero (𝕜:=ℝ)
    have he := (h₁.const_mul (-12)).sub ((h₁.pow 2).const_mul 2)
    norm_num at he
    simpa only [F,div_eq_mul_inv,inv_pow,neg_mul] using he
  rw [staticPart,integral_Ioi_of_hasDerivAt_of_nonneg' hd hh ht]
  norm_num [F]

def edgePrimitive (x : ℝ) := 2*(x-1)^2+12*(x-1)+12*log (x-1)-4/(x-1)

theorem edge_deriv {x : ℝ} (hx : 1 < x) :
    HasDerivAt edgePrimitive (4*x^3*(1/(x-1))^2) x := by
  have hp := sub_pos.mpr hx
  have h := (hasDerivAt_id' x).sub_const 1
  have h₁ := ((h.fun_pow 2).const_mul 2).fun_add (h.const_mul 12)
  refine ((h₁.fun_add ((h.log hp.ne').const_mul 12)).fun_sub
    ((hasDerivAt_const _ (4:ℝ)).fun_div h hp.ne')).congr_deriv ?_
  field_simp
  ring

theorem edge : Inner.edgePart (Layer.RN 0) 1 = 2*D-28 := by
  have h : (2:ℝ) ≤ 12 := by norm_num
  have hp (x : ℝ) (hx : x ∈ uIcc 2 12) : 1 < x := by
    rw [uIcc_of_le h] at hx
    linarith [hx.1]
  have hi : ContinuousOn (fun x : ℝ => 4*x^3*(1/(x-1))^2) (uIcc 2 12) := by
    intro x hx
    have := sub_pos.mpr (hp x hx)
    fun_prop (disch := positivity)
  have he : (∫ x in (2:ℝ)..12, 4*x^3*(1*Inner.middle (Layer.RN 0) x)^2) =
      ∫ x in (2:ℝ)..12, 4*x^3*(1/(x-1))^2 := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro x hx
    simp only [one_mul,middle_eq hx]
  rw [Inner.edgePart,he,lead_eq h,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => edge_deriv (hp x hx)) hi.intervalIntegrable]
  norm_num [edgePrimitive,D,C]
  ring

end Static

theorem static_value : staticMoment = -37 := by
  rw [staticMoment,Static.outer,Static.edge,Static.inner]
  ring

end HawkingRadiation.Charged
