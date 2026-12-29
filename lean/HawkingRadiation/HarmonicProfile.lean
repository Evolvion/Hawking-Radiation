import HawkingRadiation.StaticPart
import HawkingRadiation.ReferenceWaveGeometry

/-! # The two limiting harmonic profiles -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

/-- Optical coordinate of the limiting metric, joined to its extremal
charged core at radius two. -/
def coordinate (r : ℝ) :=
  if r ≤ 2 then 1/AStar/(r-1)+bStar else lead limitSpeed r

def radius := Function.invFunOn coordinate (Ioi 1)
def plusProfile (s : ℝ) := (radius (1/s)/s)^4-1
def minusProfile (s : ℝ) := (radius s)^4-1

def harmonicMoment := Finite.harmonicMoment plusProfile minusProfile muStar AStar bStar 0

variable {x r R s : ℝ}

theorem travel_pos (hr : 2 ≤ r) : 0 < travel limitSpeed r := by
  have hp := lt_of_lt_of_le (by have := AStar_pos; positivity) (speed_floor hr)
  have hh : 0 < r := by linarith
  unfold travel
  positivity

theorem travel_cont : ContinuousOn (travel limitSpeed) (Ici 2) := by
  intro r hr
  have hp := lt_of_lt_of_le (by have := AStar_pos; positivity) (speed_floor hr)
  have hh : 0 < r := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hr
  exact continuousWithinAt_const.div ((speed_continuous r hr).mul
    (continuousWithinAt_id.pow 2)) (mul_pos hp (sq_pos_of_pos hh)).ne'

theorem lead_anti : StrictAntiOn (lead limitSpeed) (Ici 2) := by
  intro r hr R _ h
  have hh := intervalIntegral.integral_Ioi_sub_Ioi (travel_integrable hr) h.le
  apply sub_pos.mp
  rw [lead,lead,hh]
  exact intervalIntegral.integral_pos h
    (travel_cont.mono (fun _ hx => (show 2 ≤ r from hr).trans hx.1))
    (fun _ hx => (travel_pos (le_trans hr hx.1.le)).le)
    ⟨r,left_mem_Icc.mpr h.le,travel_pos hr⟩

theorem lead_positive (hr : 2 ≤ r) : 0 < lead limitSpeed r := by
  have hs : r < r+1 := by linarith
  have hh := lead_anti hr (hr.trans hs.le) hs
  refine lt_of_le_of_lt ?_ hh
  exact setIntegral_nonneg measurableSet_Ioi fun _ hx =>
    (travel_pos ((hr.trans hs.le).trans (le_of_lt hx))).le

theorem lead_interval (hR : 2 ≤ R) : ContinuousOn (lead limitSpeed) (Icc 2 R) := by
  have hi := travel_cont.mono (show Icc 2 R ⊆ Ici 2 from Icc_subset_Ici_self)
  have hu := intervalIntegral.continuousOn_primitive_interval (μ:=volume)
    (show IntegrableOn (travel limitSpeed) (uIcc 2 R) by
      rw [uIcc_of_le hR]
      exact hi.integrableOn_Icc)
  rw [uIcc_of_le hR] at hu
  refine (continuousOn_const (c:=lead limitSpeed 2) |>.sub hu).congr ?_
  intro r hr
  rw [Pi.sub_apply,← intervalIntegral.integral_Ioi_sub_Ioi (travel_integrable (le_refl 2)) hr.1]
  unfold lead
  ring

theorem lead_deriv (hr : 2 < r) :
    HasDerivAt (lead limitSpeed) (-travel limitSpeed r) r := by
  have hc := travel_cont.mono (show Ioi (2:ℝ) ⊆ Ici 2 from Ioi_subset_Ici_self)
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
    ((travel_integrable (le_refl 2)).mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (isOpen_Ioi.mem_nhds hr))
  apply (hd.const_sub (lead limitSpeed 2)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  rw [← intervalIntegral.integral_Ioi_sub_Ioi (travel_integrable (le_refl 2)) (le_of_lt hx)]
  unfold lead
  ring

theorem lead_tail (hr : 6 ≤ r) : lead limitSpeed r = -log (1-muStar/r)/muStar := by
  let F (x : ℝ) := log (1-muStar/x)/muStar
  have hm := muStar_pos
  have hd (x : ℝ) (hx : x ∈ Ici r) : HasDerivAt F (travel limitSpeed x) x := by
    have hu := hr.trans hx
    have hp : muStar < x := by linarith [muStar_lt_two]
    have h₁ := hm.trans hp
    have h₂ : 0 < 1-muStar/x := sub_pos.mpr ((div_lt_one h₁).mpr hp)
    rw [travel,speed_tail hu]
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

theorem coordinate_left (hr : r ≤ 2) : coordinate r = 1/AStar/(r-1)+bStar :=
  ite_eq_left hr

theorem coordinate_right (hr : 2 ≤ r) : coordinate r = lead limitSpeed r := by
  rcases hr.eq_or_lt with rfl|h
  · rw [coordinate_left le_rfl,shift_eq]
    norm_num
  exact ite_eq_right h.not_ge

theorem coordinate_pos (hr : 1 < r) : 0 < coordinate r := by
  rcases le_total r 2 with hl|hl
  · rw [coordinate_left hl,shift_eq]
    have hu : 1/AStar ≤ 1/AStar/(r-1) := le_div_self (by have := AStar_pos; positivity)
      (by linarith) (by linarith)
    linarith [lead_positive (le_refl 2)]
  rw [coordinate_right hl]
  exact lead_positive hl

theorem coordinate_anti : StrictAntiOn coordinate (Ioi 1) := by
  have hL (x y : ℝ) (hx : 1 < x) (hy : y ≤ 2) (h : x < y) : coordinate y < coordinate x := by
    rw [coordinate_left hy,coordinate_left (h.le.trans hy)]
    exact add_lt_add_left (div_lt_div_of_pos_left (one_div_pos.mpr AStar_pos)
      (by linarith) (by linarith)) _
  have hR (x y : ℝ) (hx : 2 ≤ x) (h : x < y) : coordinate y < coordinate x := by
    rw [coordinate_right hx,coordinate_right (hx.trans h.le)]
    exact lead_anti hx (hx.trans h.le) h
  intro x hx y _ h
  rcases le_or_gt y 2 with hy|hy
  · exact hL _ _ hx hy h
  rcases le_or_gt 2 x with hu|hu
  · exact hR _ _ hu h
  exact (hR _ _ le_rfl hy).trans (hL _ _ hx le_rfl hu)

theorem radius_coordinate (hr : 1 < r) : radius (coordinate r) = r :=
  coordinate_anti.injOn.leftInvOn_invFunOn hr

theorem coordinate_small : Tendsto coordinate atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x := muStar)).div_atTop
    (tendsto_id (α := ℝ))).const_sub 1
  rw [sub_zero] at hh
  have hg := (hh.log one_ne_zero).neg.div_const muStar
  rw [log_one,neg_zero,zero_div] at hg
  exact hg.congr' ((eventually_ge_atTop (6:ℝ)).mono fun r hr =>
    ((coordinate_right (by linarith : 2 ≤ r)).trans (lead_tail hr)).symm)

theorem radius_spec (hs : 0 < s) : 1 < radius s ∧ coordinate (radius s) = s := by
  apply Function.invFunOn_pos
  rcases le_total s (coordinate 2) with hl|hl
  · obtain ⟨R,hR,hR'⟩ := ((eventually_ge_atTop 2).and
      (coordinate_small.eventually_lt_const hs)).exists
    have hc : ContinuousOn coordinate (Icc 2 R) :=
      (lead_interval hR).congr fun _ hx => coordinate_right hx.1
    obtain ⟨x,hx,he⟩ := intermediate_value_Icc' hR hc (show s ∈ Icc _ _ from ⟨hR'.le,hl⟩)
    exact ⟨x,show 1 < x by linarith [hx.1],he⟩
  rw [coordinate_left le_rfl] at hl
  norm_num at hl
  have ha := AStar_pos
  have hu : 1/AStar ≤ s-bStar := by rw [one_div]; linarith
  have hv := (one_div_pos.mpr ha).trans_le hu
  let r := 1+1/AStar/(s-bStar)
  have hr : 1 < r := lt_add_of_pos_right _ (by positivity)
  have hr' : r ≤ 2 := by unfold r; linarith only [(div_le_one hv).mpr hu]
  refine ⟨r,hr,?_⟩
  rw [coordinate_left hr']
  unfold r
  field_simp
  ring

theorem radius_cont (hs : 0 < s) : ContinuousAt radius s := by
  have hx := (radius_spec hs).1
  have he := (radius_spec hs).2
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := exists_between (max_lt hx hy)
    have h₁ := (max_lt_iff.mp hz).1
    have hh := coordinate_anti h₁ hx hz'
    rw [he] at hh
    filter_upwards [gt_mem_nhds hh,lt_mem_nhds hs] with v hv hv'
    obtain ⟨hp,hq⟩ := radius_spec hv'
    refine (max_lt_iff.mp hz).2.trans (lt_of_not_ge fun h => ?_)
    exact (show v < coordinate z from hv).not_ge ((coordinate_anti.antitoneOn hp h₁ h).trans_eq hq)
  intro y hy
  have h₁ := hx.trans hy
  have hh := coordinate_anti hx h₁ hy
  rw [he] at hh
  filter_upwards [lt_mem_nhds hh,lt_mem_nhds hs] with v hv hv'
  obtain ⟨hp,hq⟩ := radius_spec hv'
  exact lt_of_not_ge fun h => (show coordinate y < v from hv).not_ge
    (hq.symm.trans_le (coordinate_anti.antitoneOn h₁ hp h))

end HawkingRadiation.ReferenceWave
