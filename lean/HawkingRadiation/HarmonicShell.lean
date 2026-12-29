import HawkingRadiation.HarmonicMoment

/-! # A common primitive for the two radial ends -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open HawkingRadiation.Finite

def kernel (p : ℝ) := 2*p*(radius p)^4
def shell (a b : ℝ) := ∫ p in a..b, kernel p
def principal (c B s : ℝ) := s^2+2*c*s+2*B*log s

variable {a b d s r R c B : ℝ}

theorem kernel_cont {s : ℝ} (hs : 0 < s) : ContinuousAt kernel s := by
  have hh := radius_cont hs
  unfold kernel
  fun_prop

theorem kernel_integrable (ha : 0 < a) (hb : 0 < b) :
    IntervalIntegrable kernel volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (kernel_cont ((lt_min ha hb).trans_le hx.1)).continuousWithinAt

theorem shell_add (ha : 0 < a) (hb : 0 < b) (hd : 0 < d) :
    shell a b + shell b d = shell a d :=
  intervalIntegral.integral_add_adjacent_intervals (kernel_integrable ha hb)
    (kernel_integrable hb hd)

theorem principal_deriv (c B : ℝ) (hs : 0 < s) :
    HasDerivAt (principal c B) (2*s+2*c+2*B/s) s := by
  unfold principal
  refine ((((hasDerivAt_id' s).pow 2).add ((hasDerivAt_id' s).const_mul (2*c))).add
    ((hasDerivAt_log hs.ne').const_mul (2*B))).congr_deriv ?_
  ring

theorem shell_unit (hs : 1 ≤ s) :
    shell (1/s) s = 2*(∫ x in (1:ℝ)..s, radialRemainder x) +
      principal (cPlus muStar) (bPlus muStar 0) s +
      principal (cMinus AStar) (bMinus AStar bStar) s -
      (2+2*(cPlus muStar+cMinus AStar)) := by
  let c := cPlus muStar+cMinus AStar
  let B := bPlus muStar 0+bMinus AStar bStar
  let F (x : ℝ) := principal (cPlus muStar) (bPlus muStar 0) x +
    principal (cMinus AStar) (bMinus AStar bStar) x
  let f (x : ℝ) := 4*x+2*c+2*B/x
  have hD (x : ℝ) (hx : 0 < x) : HasDerivAt F (f x) x := by
    refine ((principal_deriv _ _ hx).add (principal_deriv _ _ hx)).congr_deriv ?_
    unfold f c B
    ring
  have hp (x : ℝ) (hx : x ∈ uIcc 1 s) : 0 < x :=
    zero_lt_one.trans_le ((uIcc_of_le hs ▸ hx : x ∈ Icc 1 s).1)
  have hc : ContinuousOn f (uIcc 1 s) := by
    intro x hx
    have := hp x hx
    unfold f
    fun_prop (disch := positivity)
  have hr : ContinuousOn (fun x => 2*radialRemainder x) (uIcc 1 s) := by
    intro x hx
    exact (continuousAt_const.mul (remainder_cont (hp x hx))).continuousWithinAt
  have hi : ContinuousOn (fun x : ℝ => -(1/x^2)) (uIcc 1 s) := by
    intro x hx
    have := hp x hx
    fun_prop (disch := positivity)
  have hg : ContinuousOn kernel ((fun x : ℝ => 1/x) '' uIcc 1 s) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (kernel_cont (one_div_pos.mpr (hp x hx))).continuousWithinAt
  have hd (x : ℝ) (hx : x ∈ uIcc 1 s) :
      HasDerivAt (fun x : ℝ => 1/x) (-(1/x^2)) x := by
    refine ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) (hp x hx).ne').congr_deriv ?_
    ring
  have hu := intervalIntegral.integral_comp_mul_deriv' hd hi hg
  rw [div_one] at hu
  have hk : ContinuousOn (fun x => (kernel ∘ (fun y : ℝ => 1/y)) x * (-(1/x^2))) (uIcc 1 s) :=
    (hg.comp (fun x hx => (hd x hx).continuousAt.continuousWithinAt) (mapsTo_image _ _)).mul hi
  rw [← shell_add (one_div_pos.mpr (zero_lt_one.trans_le hs)) zero_lt_one
    (zero_lt_one.trans_le hs),shell,intervalIntegral.integral_symm,← hu,shell,neg_add_eq_sub,
    ← intervalIntegral.integral_sub (kernel_integrable zero_lt_one (zero_lt_one.trans_le hs))
      hk.intervalIntegrable]
  have he : (∫ x in (1:ℝ)..s, kernel x - (kernel ∘ (fun y => 1/y)) x * (-(1/x^2))) =
      ∫ x in (1:ℝ)..s, 2*radialRemainder x + f x := by
    apply intervalIntegral.integral_congr
    intro x hx
    have hx' := hp x hx
    simp only [Function.comp_apply,kernel,radialRemainder,Finite.residual,plusProfile,minusProfile,f,c,B]
    field_simp
    ring
  rw [he, intervalIntegral.integral_add hr.intervalIntegrable hc.intervalIntegrable,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => hD x (hp x hx)) hc.intervalIntegrable]
  simp only [F,principal,Real.log_one]
  ring

end HawkingRadiation.ReferenceWave
