import HawkingRadiation.HarmonicProfile

/-! # Explicit coordinates at the two ends of the limiting exterior -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

def outerRadius (s : ℝ) := radius (1/s)

variable {s : ℝ}

theorem radius_inner (hs : 1/AStar ≤ s-bStar) :
    radius s = Inner.radial0 AStar (s-bStar) := by
  have ha := AStar_pos
  have hp := (one_div_pos.mpr ha).trans_le hs
  have hr : 1 < Inner.radial0 AStar (s-bStar) := by
    unfold Inner.radial0
    exact lt_add_of_pos_right _ (by positivity)
  have hl : Inner.radial0 AStar (s-bStar) ≤ 2 := by
    unfold Inner.radial0
    linarith only [(div_le_one hp).mpr hs]
  have hh : coordinate (Inner.radial0 AStar (s-bStar)) = s := by
    rw [coordinate_left hl,Inner.radial0]
    field_simp
    ring
  exact (congrArg radius hh.symm).trans (radius_coordinate hr)

theorem outer_coord (hs : 0 < s) : coordinate (outerRadius s) = 1/s :=
  (radius_spec (one_div_pos.mpr hs)).2

theorem outerRadius_large : Tendsto outerRadius atTop atTop := by
  apply tendsto_atTop.2
  intro b
  let c := max b 2
  have hc : 1 < c := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hh : Tendsto (fun s : ℝ => 1/s) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_inv_atTop_zero (𝕜 := ℝ))
  filter_upwards [hh.eventually_lt_const (coordinate_pos hc),eventually_gt_atTop 0] with v hv hp
  have hu := (radius_spec (one_div_pos.mpr hp)).1
  refine (le_max_left b 2).trans (le_of_not_gt fun h => ?_)
  have he := coordinate_anti hu hc h
  rw [← outer_coord hp] at hv
  exact hv.not_ge he.le

theorem radius_outer (hs : 0 < s) (hr : 6 ≤ outerRadius s) :
    outerRadius s = muStar/(1-exp (-muStar/s)) := by
  have hh := outer_coord hs
  have hm := muStar_pos
  have hp : 0 < outerRadius s := by linarith
  have hg : 0 < 1-muStar/outerRadius s :=
    sub_pos.mpr ((div_lt_one hp).mpr (by linarith [muStar_lt_two]))
  rw [coordinate_right (by linarith : 2 ≤ outerRadius s),lead_tail hr] at hh
  have he : -muStar/s = log (1-muStar/outerRadius s) := by
    field_simp at hh ⊢
    linarith
  rw [he,exp_log hg,sub_sub_cancel]
  field_simp

theorem minus_cont (hs : 0 < s) : ContinuousAt minusProfile s :=
  ((radius_cont hs).pow 4).sub continuousAt_const

theorem plus_cont (hs : 0 < s) : ContinuousAt plusProfile s :=
  ((((radius_cont (one_div_pos.mpr hs)).comp
    (continuousAt_const.div continuousAt_id hs.ne')).div continuousAt_id hs.ne').pow 4).sub
      continuousAt_const

end HawkingRadiation.ReferenceWave
