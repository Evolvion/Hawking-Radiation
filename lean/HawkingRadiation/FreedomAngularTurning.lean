import HawkingRadiation.FreedomAngularGeometry

/-! # Turning points for the displaced family -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom
open Angular

namespace Barrier
variable {e : Exterior} {α μ Λ w r : ℝ} (h : Barrier e α μ)
include h

theorem half_speed (hr : 6 ≤ r) : 1/2 ≤ e.g r := by
  have hp : 0 < r := by linarith
  rw [(h.tail _ hr).1]
  have hu : μ/r ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [h.mass.2])
  linarith

theorem tail_deriv (hr : 6 ≤ r) : deriv e.g r = μ/r^2 := by
  have hp : 0 < r := by linarith
  have hd : HasDerivAt (fun s => 1-μ/s) (μ/r^2) r := by
    refine (((hasDerivAt_const r μ).fun_div (hasDerivAt_id' r) hp.ne').const_sub
      1).congr_deriv ?_
    ring
  have he := (e.dg (r := r) (by linarith)).differentiableAt.hasDerivAt
  have hh : HasDerivWithinAt e.g (μ/r^2) (Ici r) r :=
    hd.hasDerivWithinAt.congr (fun _ hs => (h.tail _ (hr.trans hs)).1) (h.tail _ hr).1
  exact (uniqueDiffWithinAt_Ici r).eq_deriv _ he.hasDerivWithinAt hh

theorem vacuum (hr : 6 ≤ r) (Λ : ℝ) :
    potential e Λ r = (1-μ/r)*(μ/r^3+Λ/r^2) := by
  rw [potential,h.tail_deriv hr,(h.tail _ hr).2,(h.tail _ hr).1]
  ring

theorem tail_bounds (hr : 6 ≤ r) (hΛ : 0 ≤ Λ) :
    Λ/(2*r^2) ≤ potential e Λ r ∧ potential e Λ r ≤ (Λ+1)/r^2 := by
  have hp : 0 < r := by linarith
  have hg := h.half_speed hr
  have hm := h.mass.1
  have hu : e.g r ≤ 1 :=
    (e.speed_bounds (r := r) (by linarith)).2.1.trans (e.f_lt_one (by linarith)).le
  rw [h.vacuum hr,← (h.tail _ hr).1]
  constructor
  · have hh := mul_le_mul hg
      (le_add_of_nonneg_left (show 0 ≤ μ/r^3 by positivity) (a := Λ/r^2))
      (by positivity) (by linarith)
    exact le_trans (le_of_eq (by ring)) hh
  · refine (mul_le_of_le_one_left (by positivity) hu).trans ?_
    field_simp
    linarith only [hr,h.mass.2]

theorem decrease (hr : 6 < r) (hΛ : 0 ≤ Λ) :
    ∃ d, HasDerivAt (potential e Λ) d r ∧ d ≤ 0 := by
  have hp : 0 < r := by linarith
  let d := (Λ*r*(3*μ-2*r)+μ*(4*μ-3*r))/r^5
  have hd : HasDerivAt (fun s => (1-μ/s)*(μ/s^3+Λ/s^2)) d r := by
    have hi := hasDerivAt_id' r
    have hu := hasDerivAt_const r μ
    refine ((((hu.fun_div hi hp.ne').const_sub 1).fun_mul
      ((hu.fun_div (hi.fun_pow 3) (pow_pos hp _).ne').fun_add
        ((hasDerivAt_const r Λ).fun_div (hi.fun_pow 2) (pow_pos hp _).ne')))).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds hr] with s hs using h.vacuum hs.le _
  · exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h.mass.2]))
      (mul_nonpos_of_nonneg_of_nonpos h.mass.1 (by linarith [h.mass.2]))) (by positivity)

theorem turning (hw : 0 < w) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ α^2/10000*Λ) :
    ∃ L R, Turning e Λ w L R := by
  have hp : 0 ≤ Λ := by linarith
  have hs' : w^2 ≤ Λ/10000 := by
    linarith only [hs,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.positive.le h.unit 2) hp]
  have hc : ContinuousOn (fun r => centrifugal e r*Λ) (Icc 1 (5/4)) := by
    have ha := e.cA.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    have hf := e.cf.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    exact ((ha.mul (ha.mul hf)).div (continuousOn_id.pow 2)
      (fun r hr => (pow_pos (zero_lt_one.trans_le hr.1) _).ne')).mul_const _
  have hm (r : ℝ) (hr : r ∈ Icc (5/4:ℝ) 6) : w^2 ≤ centrifugal e r*Λ := by
    linarith only [hs,sq_nonneg w,mul_le_mul_of_nonneg_right (h.middle _ hr).2 hp]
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
  have hv : ContinuousOn (potential e Λ) (Ici 6) :=
    by
      have hh (r : ℝ) (hr : r ∈ Ici (6:ℝ)) : r ≠ 0 :=
        ne_of_gt ((by norm_num : (0:ℝ) < 6).trans_le hr)
      refine (show ContinuousOn (fun r => (1-μ/r)*(μ/r^3+Λ/r^2)) (Ici 6) from ?_).congr
        (fun _ hr => h.vacuum hr Λ)
      exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id hh)).mul
        ((continuousOn_const.div (continuousOn_id.pow 3) fun _ hr => pow_ne_zero _ (hh _ hr)).add
          (continuousOn_const.div (continuousOn_id.pow 2) fun _ hr => pow_ne_zero _ (hh _ hr)))
  have ht := (tendsto_const_nhds (x := Λ+1)).div_atTop
    (tendsto_pow_atTop (by decide : 2 ≠ 0))
  obtain ⟨x,hx,hx'⟩ := ((eventually_ge_atTop (12:ℝ)).and
    (ht.eventually_lt_const (pow_pos hw 2))).exists
  have h₁₂ : w^2 ≤ potential e Λ 12 :=
    le_trans (by linarith) (h.tail_bounds (r := 12) (by norm_num) hp).1
  obtain ⟨R,hR,hRe⟩ := intermediate_value_Icc' hx
    (hv.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr (by norm_num))))
    (show w^2 ∈ Icc (potential e Λ x) (potential e Λ 12) from
      ⟨(h.tail_bounds (by linarith : 6 ≤ x) hp).2.trans hx'.le,h₁₂⟩)
  have hR₆ : 6 ≤ R := by linarith [hR.1]
  refine ⟨L,R,hL₀,hL.2,hR.1,hLe,hRe,?_,?_,?_,?_,?_⟩
  · exact fun _ hr => h.increase _ ⟨hr.1,hr.2.trans hL.2⟩
  · exact fun _ hr => h.decrease ((show (6:ℝ) < R by linarith [hR.1]).trans_le hr) hp
  · exact fun _ hr => le_trans (by positivity) (h.tail_bounds (hR₆.trans hr) hp).1
  · intro r hr
    rcases le_total (5/4) r with hh|hh
    · exact hm r ⟨hh,hr.2⟩
    have hu := Transfer.mono_of_deriv (convex_Ioc _ _)
      (fun _ ht => h.increase _ ht)
    exact hLe.ge.trans (mul_le_mul_of_nonneg_right
      (hu ⟨hL₀,hL.2⟩ ⟨hL₀.trans_le hr.1,hh⟩ hr.1) hp)
  · intro r hr
    have hu : AntitoneOn (potential e Λ) (Ici 6) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici _) hv
      · rw [interior_Ici]
        exact fun _ ht => (h.decrease ht hp).choose_spec.1.differentiableAt.differentiableWithinAt
      · rw [interior_Ici]
        intro t ht
        obtain ⟨d,hd,hd'⟩ := h.decrease ht hp
        rwa [hd.deriv]
    exact hRe.ge.trans (hu hr.1 (hr.1.trans hr.2) hr.2)

end Barrier

end HawkingRadiation.Freedom
