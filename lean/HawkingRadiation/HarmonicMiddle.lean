import HawkingRadiation.HarmonicShell

/-! # Integration across the transition region -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

variable {r R : ℝ}

def shellDensity (x : ℝ) := 2*lead limitSpeed x*x^4*travel limitSpeed x

theorem lead_between (hr : 2 ≤ r) (hR : r ≤ R) :
    ContinuousOn (lead limitSpeed) (Icc r R) :=
  (lead_interval (hr.trans hR)).mono (Icc_subset_Icc_left hr)

theorem travel_between (hr : 2 ≤ r) : ContinuousOn (travel limitSpeed) (Icc r R) :=
  travel_cont.mono (fun _ hx => hr.trans hx.1)

theorem shellDensity_cont (hr : 2 ≤ r) (hR : r ≤ R) :
    ContinuousOn shellDensity (Icc r R) := by
  have hh := lead_between hr hR
  have ht := travel_between (R:=R) hr
  unfold shellDensity
  fun_prop

theorem shell_lead (hr : 2 ≤ r) (hR : r ≤ R) :
    shell (lead limitSpeed R) (lead limitSpeed r) = ∫ x in r..R, shellDensity x := by
  have hg : ContinuousOn kernel (lead limitSpeed '' uIcc r R) := by
    rw [uIcc_of_le hR]
    rintro _ ⟨x,hx,rfl⟩
    exact (kernel_cont (lead_positive (hr.trans hx.1))).continuousWithinAt
  have hl := lead_between hr hR
  have ht := (travel_between (R:=R) hr).neg
  rw [← uIcc_of_le hR] at hl ht
  have hd (x : ℝ) (hx : x ∈ Ioo (min r R) (max r R)) :
      HasDerivWithinAt (lead limitSpeed) (-travel limitSpeed x) (Ioi x) x := by
    rw [min_eq_left hR,max_eq_right hR] at hx
    exact (lead_deriv (hr.trans_lt hx.1)).hasDerivWithinAt
  have hh := intervalIntegral.integral_comp_mul_deriv'' hl hd ht hg
  rw [shell,intervalIntegral.integral_symm,← hh,← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hR]
  intro x hx
  have hp := hr.trans hx.1
  have he : radius (lead limitSpeed x) = x := by
    rw [← coordinate_right hp,radius_coordinate (by linarith)]
  simp only [Function.comp_apply,kernel,he,shellDensity]
  ring

theorem middle_shell :
    shell (lead limitSpeed 12) (lead limitSpeed 2) =
      Inner.edgePart limitSpeed 1 + 2^4*(lead limitSpeed 2)^2 := by
  let F (x : ℝ) := x^4*(lead limitSpeed x)^2
  let f (x : ℝ) := 4*x^3*(lead limitSpeed x)^2
  have h : (2:ℝ) ≤ 12 := by norm_num
  have hl := lead_interval h
  have hc : ContinuousOn F (Icc 2 12) := by unfold F; fun_prop
  have hf : ContinuousOn f (Icc 2 12) := by unfold f; fun_prop
  have hd (x : ℝ) (hx : x ∈ Ioo (2:ℝ) 12) :
      HasDerivAt F (f x - shellDensity x) x := by
    refine (((hasDerivAt_id' x).pow 4).mul ((lead_deriv hx.1).pow 2)).congr_deriv ?_
    simp only [Pi.pow_apply,f,shellDensity]
    ring
  have hi := hf.intervalIntegrable_of_Icc (μ:=volume) h
  have hj := (shellDensity_cont le_rfl h).intervalIntegrable_of_Icc (μ:=volume) h
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f':=fun x => f x -
    shellDensity x) h hc hd (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj] at he
  have hu : (∫ x in (2:ℝ)..12, 4*x^3*(1*Inner.middle limitSpeed x)^2) =
      ∫ x in (2:ℝ)..12, f x := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le h]
    intro x hx
    simp only [one_mul,middle_eq hx,f]
  rw [shell_lead le_rfl h,Inner.edgePart,hu]
  unfold F at he
  linarith only [he]

end HawkingRadiation.ReferenceWave
