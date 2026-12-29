import HawkingRadiation.ChargedStaticData

/-! # The extremal charged harmonic coordinate -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open ReferenceWave

variable {r x : ℝ}

theorem travel_eq (hr : 1 < r) : travel (Layer.RN 0) r = 1/(r-1)^2 := by
  have hp := zero_lt_one.trans hr
  have h := sub_pos.mpr hr
  unfold travel Layer.RN
  simp only [sub_zero]
  field_simp

theorem travel_deriv (hr : 1 < r) :
    HasDerivAt (fun x : ℝ => -1/(x-1)) (travel (Layer.RN 0) r) r := by
  rw [travel_eq hr]
  refine ((hasDerivAt_const r (-1:ℝ)).fun_div ((hasDerivAt_id' r).sub_const 1)
    (sub_pos.mpr hr).ne').congr_deriv ?_
  ring

theorem lead_eq (hr : 2 ≤ r) : lead (Layer.RN 0) r = 1/(r-1) := by
  have hp : 1 < r := by linarith
  have hd (x : ℝ) (hx : x ∈ Ici r) := travel_deriv (hp.trans_le hx)
  have he (x : ℝ) (hx : x ∈ Ioi r) : 0 ≤ travel (Layer.RN 0) x := by
    rw [travel_eq (hp.trans hx)]
    positivity
  have ht : Tendsto (fun x : ℝ => -1/(x-1)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id
  rw [lead,integral_Ioi_of_hasDerivAt_of_nonneg' hd he ht]
  ring

theorem middle_eq (hr : r ∈ Icc (2:ℝ) 12) : Inner.middle (Layer.RN 0) r = 1/(r-1) := by
  have hu (x : ℝ) (hx : x ∈ uIcc r 12) : 1 < x := by
    rw [uIcc_of_le hr.2] at hx
    linarith [hr.1,hx.1]
  have hi : ContinuousOn (travel (Layer.RN 0)) (uIcc r 12) := by
    refine ContinuousOn.congr (f:=fun x : ℝ => 1/(x-1)^2) ?_ (fun _ hx => travel_eq (hu _ hx))
    intro x hx
    have := sub_pos.mpr (hu x hx)
    fun_prop (disch := positivity)
  rw [Inner.middle,lead_eq (by norm_num),intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => travel_deriv (hu x hx)) hi.intervalIntegrable]
  ring

end HawkingRadiation.Charged
