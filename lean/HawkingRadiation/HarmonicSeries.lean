import HawkingRadiation.HarmonicEnds

/-! # Expansion at infinity with a controlled third coefficient -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Series

/-- Remove a constant coefficient and multiply the remainder by the radius. -/
def nextTerm (f : ℝ → ℝ) (a s : ℝ) := s*(f s-a)

variable {a b c d m s : ℝ} {f : ℝ → ℝ}

theorem previous (h : Tendsto (nextTerm f a) atTop (𝓝 b)) :
    Tendsto f atTop (𝓝 a) := by
  have hh := (h.div_atTop (tendsto_id (α:=ℝ))).add_const a
  rw [zero_add] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [nextTerm,id_eq,mul_div_cancel_left₀ _ hx.ne',sub_add_cancel]

structure Three (f : ℝ → ℝ) (a b c : ℝ) : Prop where
  third : Tendsto (nextTerm (nextTerm (nextTerm f 1) a) b) atTop (𝓝 c)

theorem Three.second (h : Three f a b c) :
    Tendsto (nextTerm (nextTerm f 1) a) atTop (𝓝 b) := previous h.third

theorem Three.first (h : Three f a b c) :
    Tendsto (nextTerm f 1) atTop (𝓝 a) := previous h.second

theorem Three.limit (h : Three f a b c) : Tendsto f atTop (𝓝 1) := previous h.first

theorem Three.fourth (h : Three f a b c) :
    Tendsto (nextTerm (nextTerm (nextTerm (fun s => f s ^ 4) 1) (4*a))
      (6*a^2+4*b)) atTop (𝓝 (4*c+12*a*b+4*a^3)) := by
  have he := (((h.third.const_mul 4).add
    ((h.second.const_mul 6).mul (h.first.add_const a))).add
      ((h.first.pow 3).const_mul 4)).add ((h.first.pow 4).div_atTop (tendsto_id (α:=ℝ)))
  rw [show 4*c+6*b*(a+a)+4*a^3+0 = 4*c+12*a*b+4*a^3 by ring] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [nextTerm,id_eq]
  field_simp
  ring

def denominator (m s : ℝ) := s*(1-exp (-m/s))/m

theorem denominator_series (hm : 0 < m) :
    Three (denominator m) (-m/2) (m^2/6) (-(m^3)/24) := by
  refine ⟨?_⟩
  have hs : Tendsto (fun x : ℝ => m^4/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hs (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop m] with x hx
  have hp := hm.trans_le hx
  have hh : |-m/x| ≤ 1 := by rw [neg_div,abs_neg,abs_of_pos (div_pos hm hp)]; exact (div_le_one hp).mpr hx
  have he := Real.exp_bound hh (by decide : 0 < 5)
  rw [neg_div,abs_neg,abs_of_pos (div_pos hm hp)] at he
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  rw [Real.dist_eq]
  unfold nextTerm denominator
  rw [abs_le]
  have hl := (abs_le.mp he).1
  have hu := (abs_le.mp he).2
  field_simp at hl hu ⊢
  constructor <;> linarith only [hl,hu,show 0 ≤ m^5 by positivity]

theorem Three.inv (h : Three f a b c) :
    Three (fun s => (f s)⁻¹) (-a) (a^2-b) (2*a*b-a^3-c) := by
  refine ⟨?_⟩
  have hh := ((h.third.neg.add (h.second.const_mul a)).sub
    (h.first.const_mul (a^2-b))).div h.limit one_ne_zero
  rw [show (-c+a*b-(a^2-b)*a)/1=2*a*b-a^3-c by ring] at hh
  refine hh.congr' ?_
  filter_upwards [h.limit.eventually_ne one_ne_zero] with x hx
  simp only [nextTerm,Pi.div_apply]
  field_simp
  ring

theorem outer : Three (fun s => outerRadius s/s) (muStar/2) (muStar^2/12) 0 := by
  have hm := muStar_pos
  have hh := (denominator_series hm).inv
  rw [show -(-muStar/2) = muStar/2 by ring,
      show (-muStar/2)^2-muStar^2/6 = muStar^2/12 by ring,
      show 2*(-muStar/2)*(muStar^2/6)-(-muStar/2)^3-(-(muStar^3)/24)=0 by ring] at hh
  refine ⟨hh.third.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0,outerRadius_large.eventually (eventually_ge_atTop 6)]
    with x hx hr
  have hhx : (denominator muStar x)⁻¹ = outerRadius x/x := by
    rw [radius_outer hx hr,denominator]
    simp only [inv_div]
    simp [div_eq_mul_inv,mul_comm,mul_left_comm]
  simp only [nextTerm,hhx]

theorem inner : Three radius (1/AStar) (bStar/AStar) (bStar^2/AStar) := by
  have ha := AStar_pos
  have ht : Tendsto (fun s => s-bStar) atTop atTop := by
    simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id
  have hh := ((tendsto_const_nhds (x:=bStar)).div_atTop ht).const_add 1
  rw [add_zero] at hh
  refine ⟨?_⟩
  have hw := hh.const_mul (bStar^2/AStar)
  rw [mul_one] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_ge_atTop (1/AStar+bStar)] with x hx
  have he : 1/AStar ≤ x-bStar := by linarith
  have hp := (one_div_pos.mpr ha).trans_le he
  simp only [nextTerm,radius_inner he,Inner.radial0]
  field_simp
  ring

end HawkingRadiation.ReferenceWave.Series
