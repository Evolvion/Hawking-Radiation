import HawkingRadiation.HarmonicMiddle

/-! # The static Schwarzschild flux and field -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.OuterEnd

open Transfer

def speed (x : ℝ) := schwarzschild muStar x
def flux (r : ℝ) := ∫ x in (12:ℝ)..r, -(1*x^2)/speed x
def field := Outer.field0 muStar 1

variable {x r R : ℝ}

theorem floor (hx : 6 < x) : 1/2 < speed x := by
  have hp : 0 < x := by linarith
  unfold speed schwarzschild
  have he : muStar/x < 1/2 := (div_lt_iff₀ hp).mpr (by linarith [muStar_lt_two])
  linarith

theorem positive (hx : 6 < x) : 0 < speed x := lt_trans (by norm_num) (floor hx)

theorem speed_deriv (hx : 6 < x) : HasDerivAt speed (muStar/x^2) x := by
  refine (((hasDerivAt_const x muStar).fun_div (hasDerivAt_id' x) (by linarith :
    x ≠ 0)).const_sub 1).congr_deriv ?_
  ring

private theorem deriv_integral {f : ℝ → ℝ} (hc : ContinuousOn f (Ioi 6)) (hx : 6 < x) :
    HasDerivAt (fun r => ∫ y in (12:ℝ)..r, f y) (f x) x := by
  have hi : IntervalIntegrable f volume 12 x := by
    refine (hc.mono ?_).intervalIntegrable
    intro y hy
    exact (lt_min (by norm_num : (6:ℝ) < 12) hx).trans_le hy.1
  exact intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (isOpen_Ioi.mem_nhds hx))

theorem flux_deriv (hx : 6 < x) : HasDerivAt flux (-(x^2)/speed x) x := by
  have hc : ContinuousOn (fun y : ℝ => -(1*y^2)/speed y) (Ioi 6) := by
    intro y hy
    exact (ContinuousAt.div (by fun_prop) (speed_deriv hy).continuousAt
      (positive hy).ne').continuousWithinAt
  have he := deriv_integral hc hx
  rw [one_mul] at he
  exact he

theorem field_deriv (hx : 6 < x) :
    HasDerivAt field (flux x/x^2/speed x) x := by
  have hc : ContinuousOn (fun y => 1*(flux y/y^2)/speed y) (Ioi 6) := by
    intro y hy
    have hp : 0 < y := lt_trans (by norm_num) hy
    have hf := (flux_deriv hy).continuousAt
    have hs := (speed_deriv hy).continuousAt
    have hg := positive hy
    fun_prop (disch := positivity)
  have he := deriv_integral hc hx
  rw [one_mul] at he
  exact he

theorem flux_zero : flux 12 = 0 := by simp [flux]
theorem field_zero : field 12 = 0 := by simp [field,Outer.field0]

theorem flux_cont : ContinuousOn flux (Ici 12) :=
  fun _ hx => (flux_deriv (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt

theorem field_cont : ContinuousOn field (Ici 12) :=
  fun _ hx => (field_deriv (lt_of_lt_of_le (by norm_num) hx)).continuousAt.continuousWithinAt

theorem shell_deriv (hx : 6 < x) :
    HasDerivAt (fun r => -2*lead limitSpeed r*flux r - 2*field r) (shellDensity x) x := by
  have hu : 2 < x := by linarith
  have hp : 0 < x := by linarith
  have hg := positive hx
  refine ((((lead_deriv hu).const_mul (-2)).fun_mul (flux_deriv hx)).fun_sub
    ((field_deriv hx).const_mul 2)).congr_deriv ?_
  rw [shellDensity,travel,speed_tail hx.le]
  change -2 * -(1/(speed x*x^2))*flux x + -2*lead limitSpeed x*(-(x^2)/speed x) -
    2*(flux x/x^2/speed x) = 2*lead limitSpeed x*x^4*(1/(speed x*x^2))
  field_simp
  ring

theorem shell_eq (hr : 12 ≤ r) :
    shell (lead limitSpeed r) (lead limitSpeed 12) =
      -2*lead limitSpeed r*flux r - 2*field r := by
  have hc := (shellDensity_cont (by norm_num) hr).intervalIntegrable_of_Icc (μ:=volume) hr
  have hd (x : ℝ) (hx : x ∈ uIcc 12 r) : 6 < x := by
    rw [uIcc_of_le hr] at hx
    linarith [hx.1]
  rw [shell_lead (by norm_num) hr,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => shell_deriv (hd x hx)) hc,flux_zero,field_zero]
  ring

end HawkingRadiation.ReferenceWave.OuterEnd
