import HawkingRadiation.PrecisionJoins

/-! # Exact primitive and compensated inner endpoint -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

/-- The antiderivative of p r(p)⁴ in the extremal core. -/
def J (p : ℝ) :=
  let u := p-bStar
  p^2/2 + cMinus AStar*p + bMinus AStar bStar*log u -
    (6*bStar/AStar^2 + 4/AStar^3)/u -
    (4*bStar/AStar^3 + 1/AStar^4)/(2*u^2) - bStar/(3*AStar^4*u^3)

variable {p s : ℝ}

lemma join_pos : 0 < lead limitSpeed (Stability.radius (1/4)) :=
  lead_positive (radius_pos right).le

lemma translated_pos (hp : lead limitSpeed (Stability.radius (1/4)) ≤ p) :
    0 < p-bStar := by
  rw [inner_lead (radius_pos right).le le_rfl] at hp
  have hh : 0 < Stability.radius (1/4)-1 := by linarith [radius_pos right]
  exact (div_pos (one_div_pos.mpr AStar_pos) hh).trans_le (by linarith)

lemma radius_formula (hp : lead limitSpeed (Stability.radius (1/4)) ≤ p) :
    radius p = 1+1/AStar/(p-bStar) := by
  obtain ⟨hr,he⟩ := radius_spec (join_pos.trans_le hp)
  have hc : radius p ≤ Stability.radius (1/4) := by
    refine (coordinate_anti.le_iff_ge (show Stability.radius (1/4) ∈ Ioi 1 from
      by rw [mem_Ioi]; linarith [radius_pos right]) hr).mp ?_
    rw [coordinate_right (radius_pos right).le,he]
    exact hp
  rw [inner_coordinate hc] at he
  rw [← show 1/AStar/(radius p-1) = p-bStar by linarith]
  have ha := AStar_pos
  field_simp
  ring

private lemma deriv_J (hp : lead limitSpeed (Stability.radius (1/4)) ≤ p) :
    HasDerivAt J (p*radius p^4) p := by
  have hu := translated_pos hp
  have ha := AStar_pos
  have d := hasDerivAt_id' p
  have du := d.sub_const bStar
  have h₀ := (((d.fun_pow 2).div_const 2).fun_add (d.const_mul (cMinus AStar))).fun_add
    ((du.log hu.ne').const_mul (bMinus AStar bStar))
  have h₁ := (hasDerivAt_const p (6*bStar/AStar^2 + 4/AStar^3)).fun_div du hu.ne'
  have h₂ := (hasDerivAt_const p (4*bStar/AStar^3 + 1/AStar^4)).fun_div
    ((du.fun_pow 2).const_mul 2) (by positivity)
  have h₃ := (hasDerivAt_const p bStar).fun_div ((du.fun_pow 3).const_mul (3*AStar^4))
    (by positivity)
  refine (((h₀.fun_sub h₁).fun_sub h₂).fun_sub h₃).congr_deriv ?_
  rw [radius_formula hp]
  simp only [cMinus,bMinus,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

lemma core_integral (hs : lead limitSpeed (Stability.radius (1/4)) ≤ s) :
    shell (lead limitSpeed (Stability.radius (1/4))) s =
      2*J s - 2*J (lead limitSpeed (Stability.radius (1/4))) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun p => 2*J p) ?_ (kernel_integrable join_pos (join_pos.trans_le hs))
  intro p hp
  rw [uIcc_of_le hs] at hp
  exact ((deriv_J hp.1).const_mul 2).congr_deriv (by rw [kernel]; ring)

lemma compensation :
    Tendsto (fun s => 2*J s-principal (cMinus AStar) (bMinus AStar bStar) s) atTop (𝓝 0) := by
  have ht : Tendsto (fun s => s-bStar) atTop atTop := by
    simp_rw [sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ tendsto_id
  have hv := (tendsto_inv_atTop_zero.comp ht)
  let a := 6*bStar/AStar^2+4/AStar^3
  let c := 4*bStar/AStar^3+1/AStar^4
  let d := bStar/(3*AStar^4)
  have hh := ((((InnerEnd.log_shift.const_mul (2*bMinus AStar bStar)).sub
    (hv.const_mul (2*a))).sub ((hv.pow 2).const_mul c)).sub ((hv.pow 3).const_mul (2*d)))
  norm_num only [zero_pow,mul_zero,sub_zero] at hh
  refine hh.congr fun s => ?_
  simp only [Function.comp_apply,a,c,d,J,ReferenceWave.principal,div_eq_mul_inv,mul_inv,inv_pow]
  ring

theorem inner_limit :
    Tendsto (fun s => shell (lead limitSpeed (Stability.radius (1/4))) s -
      principal (cMinus AStar) (bMinus AStar bStar) s) atTop
      (𝓝 (-2 * J (lead limitSpeed (Stability.radius (1/4))))) := by
  have hh := compensation.sub_const (2*J (lead limitSpeed (Stability.radius (1/4))))
  rw [zero_sub,← neg_mul] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop (lead limitSpeed (Stability.radius (1/4)))] with s hs
  rw [core_integral hs]
  ring

end HawkingRadiation.Precision.Harmonic
