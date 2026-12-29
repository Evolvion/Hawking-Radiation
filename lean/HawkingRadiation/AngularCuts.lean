import HawkingRadiation.AngularGeometry

/-! Locating both turning points, with quantitative room for the
inner charged comparison and the outer inverse-square comparison. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

variable {e : Exterior} {α δ μ r Λ w L R : ℝ}

def foot (e : Exterior) (α w : ℝ) := 8*(e.τ+w)/α

namespace Matched
variable (h : Matched e α δ μ)
include h

theorem turning (hw : 0 < w) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ α^2/10000*Λ) :
    ∃ L R, Turning e Λ w L R := by
  have hp : 0 ≤ Λ := by linarith
  have hc : ContinuousOn (fun r => centrifugal e r*Λ) (Icc 1 (5/4)) := by
    have ha := e.cA.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    have hf := e.cf.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    exact ((ha.mul (ha.mul hf)).div (continuousOn_id.pow 2)
      (fun r hr => (pow_pos (zero_lt_one.trans_le hr.1) _).ne')).mul_const _
  have hm (r : ℝ) (hr : r ∈ Icc (5/4:ℝ) 6) : w^2 ≤ centrifugal e r*Λ :=
    hs.trans (mul_le_mul_of_nonneg_right
      ((div_le_div_of_nonneg_left (sq_nonneg α) (by norm_num) (by norm_num)).trans
        (h.middle hr)) hp)
  have he : centrifugal e 1*Λ ≤ w^2 := by
    simp [centrifugal,Exterior.g,e.horizon,sq_nonneg]
  obtain ⟨L,hL,hLe⟩ := intermediate_value_Icc (by norm_num) hc
    (show w^2 ∈ Icc (centrifugal e 1*Λ) (centrifugal e (5/4)*Λ) from
      ⟨he,hm _ (by norm_num)⟩)
  have hL₀ : 1 < L := hL.1.lt_of_ne (by
    intro he
    rw [← he] at hLe
    simp [centrifugal,Exterior.g,e.horizon] at hLe
    exact (pow_pos hw 2).ne hLe)
  have hv : ContinuousOn (potential e Λ) (Ici 6) := by
    refine (show ContinuousOn (fun r => (1-μ/r)*(μ/r^3+Λ/r^2)) (Ici 6) from ?_).congr
      (fun _ hr => h.vacuum hr Λ)
    have hh (r : ℝ) (hr : r ∈ Ici (6:ℝ)) : r ≠ 0 :=
      ne_of_gt ((by norm_num : (0:ℝ) < 6).trans_le hr)
    exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id hh)).mul
      ((continuousOn_const.div (continuousOn_id.pow 3) fun _ hr => pow_ne_zero _ (hh _ hr)).add
        (continuousOn_const.div (continuousOn_id.pow 2) fun _ hr => pow_ne_zero _ (hh _ hr)))
  have ht : Tendsto (potential e Λ) atTop (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := μ)).div_atTop
      (tendsto_id : Tendsto (fun r : ℝ => r) atTop atTop)
    have h₁ := (tendsto_const_nhds (x := μ)).div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
    have h₂ := (tendsto_const_nhds (x := Λ)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hy := (hu.const_sub 1).mul (h₁.add h₂)
    rw [add_zero,mul_zero] at hy
    refine hy.congr' ?_
    filter_upwards [eventually_ge_atTop (6:ℝ)] with r hr
    exact (h.vacuum hr Λ).symm
  have h₁₂ : w^2 ≤ potential e Λ 12 := by
    refine hs.trans (le_trans ?_ (h.vacuum_lower (by norm_num : (6:ℝ) ≤ 12) hp))
    have hu := pow_le_pow_left₀ h.positive.le h.unit 2
    linarith [mul_le_mul_of_nonneg_right hu hp]
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (12:ℝ)).and
    (ht.eventually_lt_const (pow_pos hw 2))).exists
  obtain ⟨R,hR,hRe⟩ := intermediate_value_Icc' hx
    (hv.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))
    (show w^2 ∈ Icc (potential e Λ x) (potential e Λ 12) from ⟨hx'.le,h₁₂⟩)
  refine ⟨L,R,hL₀,hL.2,hR.1,hLe,hRe,?_,?_,?_,?_,?_⟩
  · intro r hr
    obtain ⟨d,hd,hd'⟩ := h.increase (r := r) ⟨hr.1,hr.2.trans hL.2⟩
    exact ⟨d,hd,hd'.le⟩
  · intro r hr
    exact h.decrease ((show (6:ℝ) < R by linarith [hR.1]).trans_le hr) hp
  · intro r hr
    exact le_trans (by positivity) (h.vacuum_lower
      ((show (6:ℝ) ≤ R by linarith [hR.1]).trans hr) hp)
  · intro r hr
    rcases le_total (5/4) r with hh|hh
    · exact hm r ⟨hh,hr.2⟩
    have ht : MonotoneOn (centrifugal e) (Ioc 1 (5/4)) :=
      Transfer.mono_of_deriv (convex_Ioc _ _) fun _ ht => by
        obtain ⟨d,hd,hd'⟩ := h.increase ht
        exact ⟨d,hd,hd'.le⟩
    exact hLe.ge.trans (mul_le_mul_of_nonneg_right
      (ht ⟨hL₀,hL.2⟩ ⟨hL₀.trans_le hr.1,hh⟩ hr.1) hp)
  · intro r hr
    have ht : AntitoneOn (potential e Λ) (Ici 6) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) hv
      · rw [interior_Ici]
        exact fun _ ht => (h.decrease ht hp).choose_spec.1.differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        obtain ⟨d,hd,hd'⟩ := h.decrease ht hp
        rwa [hd.deriv]
    exact hRe.ge.trans (ht hr.1 (hr.1.trans hr.2) hr.2)

theorem foot_bounds (hw : 0 < w) :
    0 < foot e α w ∧ 8*w ≤ α*foot e α w ∧ 8*δ ≤ foot e α w := by
  have hp := h.positive
  have ht := e.temperature.1
  unfold foot
  refine ⟨by positivity,?_,?_⟩
  · rw [mul_div_cancel₀ _ hp.ne']
    linarith
  · rw [le_div_iff₀ hp,h.temperature]
    linarith [mul_le_mul_of_nonneg_left h.floor h.charge.1.le]

theorem near_turn (ht : Turning e Λ w L R) (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    L-1+δ ≤ foot e α w := by
  have he := ht.at_left
  rw [h.charged ⟨ht.left.le,by linarith [ht.cap]⟩,div_mul_eq_mul_div,
    div_eq_iff (pow_pos (zero_lt_one.trans ht.left) 4).ne'] at he
  have hL : L^4 ≤ 4 := by
    have hh := pow_le_pow_left₀ (zero_lt_one.trans ht.left).le ht.cap 4
    norm_num at hh
    linarith
  have hp := h.positive
  have hd := h.charge.1
  have hl := sub_pos.mpr ht.left
  have ha := e.A_pos (r := 1) le_rfl
  have hi : α*(L-1) ≤ 2*w := by
    apply le_of_sq_le_sq _ (by positivity)
    have hu := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hp.le h.floor 2)
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := L-1) hd.le) hl.le)
        (by positivity) (by positivity))
      (show 1 ≤ Λ by linarith) zero_le_one (by positivity)
    linarith only [hu,he,mul_le_mul_of_nonneg_left hL (sq_nonneg w)]
  obtain ⟨_,hw',hd'⟩ := h.foot_bounds hw
  apply le_of_mul_le_mul_left _ hp
  linarith [mul_le_mul_of_nonneg_left hd' hp.le]

theorem far_turn (ht : Turning e Λ w L R) (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    1/(4*w) ≤ R := by
  have hr : 0 < R := by linarith [ht.far]
  have hh := h.vacuum_lower (r := R) (by linarith [ht.far]) (by linarith : 0 ≤ Λ)
  rw [ht.at_right,div_le_iff₀ (by positivity)] at hh
  rw [div_le_iff₀ (by positivity)]
  apply le_of_sq_le_sq _ (by positivity)
  linarith

end Matched
end HawkingRadiation.Angular
