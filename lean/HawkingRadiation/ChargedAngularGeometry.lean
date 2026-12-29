import HawkingRadiation.ChargedFamily
import HawkingRadiation.AngularBarrier

/-!
# The angular turning points for Reissner–Nordström

The charged tail retains the inverse-square lower barrier. Its potential
decreases for r ≥ 6, by the signs of g′−g/r and g″.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open Angular

structure Model (e : Exterior) (τ : ℝ) : Prop where
  range : τ ∈ Ioc (0:ℝ) (1/4)
  lapse : ∀ r, e.A r = 1
  metric : e.g = Layer.RN τ

variable {e : Exterior} {τ r Λ w L R : ℝ}

theorem model (hτ : τ ∈ Ioc (0:ℝ) (1/4)) : Model (exterior τ) τ := by
  refine ⟨hτ,?_,(family hτ).metric⟩
  intro r
  rw [exterior_eq ⟨hτ.1,by linarith [hτ.2]⟩]
  rfl

namespace Model

def slope (τ r : ℝ) := (2-τ)/r^2-2*(1-τ)/r^3

theorem dslope (τ : ℝ) (hr : 0 < r) :
    HasDerivAt (slope τ) (-2*(2-τ)/r^3+6*(1-τ)/r^4) r := by
  have h := hasDerivAt_id' r
  refine (((hasDerivAt_const _ (2-τ)).fun_div (h.fun_pow 2) (by positivity)).fun_sub
    ((hasDerivAt_const _ (2*(1-τ))).fun_div (h.fun_pow 3) (by positivity))).congr_deriv ?_
  norm_num
  field_simp
  ring

variable (h : Model e τ)
include h

theorem metric_eq (hr : 0 < r) : r^2*e.g r = (r-1+τ)*(r-1) := by
  rw [h.metric,Layer.RN]
  field_simp
  ring

theorem dg (hr : 0 < r) : HasDerivAt e.g (slope τ r) r := by
  rw [h.metric]
  have hi := hasDerivAt_id' r
  have hm := (((hasDerivAt_const _ (1:ℝ)).fun_div hi hr.ne').const_sub 1).fun_mul
    (((hasDerivAt_const _ (1-τ)).fun_div hi hr.ne').const_sub 1)
  refine hm.congr_deriv ?_
  unfold slope
  field_simp
  ring

theorem half_speed (hr : 6 ≤ r) : 1/2 ≤ e.g r := by
  have hp : 0 < r := by linarith
  have hh : 5/6 ≤ 1 - 1/r := by field_simp; linarith
  have hh' : 5/6 ≤ 1 - (1-τ)/r := by field_simp; linarith [h.range.1]
  rw [h.metric,Layer.RN]
  exact (by norm_num : (1:ℝ)/2 ≤ 5/6*(5/6)).trans
    (mul_le_mul hh hh' (by norm_num) (by linarith))

theorem slope_bounds (hr : 6 ≤ r) :
    0 ≤ slope τ r ∧ slope τ r ≤ e.g r/r ∧ -2*(2-τ)/r^3+6*(1-τ)/r^4 ≤ 0 := by
  have hp : 0 < r := by linarith
  have ht := h.range
  have he := mul_le_mul_of_nonneg_right ht.2 hp.le
  have hh := mul_nonneg ht.1.le hp.le
  unfold slope
  refine ⟨?_,le_trans ?_ (div_le_div_of_nonneg_right (h.half_speed hr) hp.le),?_⟩
  all_goals field_simp; linarith [ht.1,ht.2,mul_le_mul_of_nonneg_right hr hp.le]

theorem potential_eq (hr : 0 < r) (Λ : ℝ) :
    potential e Λ r = e.g r*(slope τ r/r + Λ/r^2) := by
  rw [potential,(h.dg hr).deriv,h.lapse,one_mul]

theorem tail_bounds (hr : 6 ≤ r) (hΛ : 0 ≤ Λ) :
    Λ/(2*r^2) ≤ potential e Λ r ∧ potential e Λ r ≤ (Λ+1)/r^2 := by
  have hp : 0 < r := by linarith
  have hg := h.half_speed hr
  have hs := h.slope_bounds hr
  have hu : e.g r ≤ 1 :=
    (e.speed_bounds (r := r) (by linarith)).2.1.trans (e.f_lt_one (by linarith)).le
  rw [h.potential_eq hp]
  constructor
  · have hh := mul_le_mul hg
      (le_add_of_nonneg_left (div_nonneg hs.1 hp.le) (a := Λ/r^2))
      (by positivity) (by linarith)
    exact le_trans (le_of_eq (by ring)) hh
  · refine (mul_le_of_le_one_left (add_nonneg (div_nonneg hs.1 hp.le) (by positivity)) hu).trans ?_
    have ht := div_le_div_of_nonneg_right
      (hs.2.1.trans (div_le_div_of_nonneg_right hu hp.le)) hp.le
    exact (add_le_add ht le_rfl).trans_eq (by ring)

theorem decrease (hr : 6 ≤ r) (hΛ : 0 ≤ Λ) :
    ∃ d, HasDerivAt (potential e Λ) d r ∧ d ≤ 0 := by
  have hp : 0 < r := by linarith
  have hs := h.slope_bounds hr
  have hg := (e.speed_bounds (r := r) (by linarith)).1
  let d := (slope τ r-e.g r/r)*(slope τ r/r+Λ/r^2) +
    e.g r*((-2*(2-τ)/r^3+6*(1-τ)/r^4)/r-Λ/r^3)
  have hd : HasDerivAt (fun x => e.g x*(slope τ x/x+Λ/x^2)) d r := by
    have hi := hasDerivAt_id' r
    refine ((h.dg hp).fun_mul (((dslope τ hp).fun_div hi hp.ne').fun_add
      ((hasDerivAt_const _ Λ).fun_div (hi.fun_pow 2) (by positivity)))).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds hp] with x hx using h.potential_eq hx _
  · exact add_nonpos (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.2.1)
      (add_nonneg (div_nonneg hs.1 hp.le) (by positivity)))
      (mul_nonpos_of_nonneg_of_nonpos hg.le
        (sub_nonpos.mpr ((div_nonpos_of_nonpos_of_nonneg hs.2.2 hp.le).trans (by positivity))))

theorem centrifugal_eq (hr : 0 < r) :
    centrifugal e r = (r-1+τ)*(r-1)/r^4 := by
  rw [centrifugal,h.lapse,one_mul,← h.metric_eq hr]
  field_simp

theorem increase (hr : r ∈ Ioc (1:ℝ) (5/4)) :
    ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 ≤ d := by
  have hp := zero_lt_one.trans hr.1
  let d := ((2-r)*2*(r-1)+(4-3*r)*τ)/r^5
  have hd : HasDerivAt (fun s => (s-1+τ)*(s-1)/s^4) d r := by
    have hi := (hasDerivAt_id' r).sub_const 1
    refine ((((hi.add_const τ).fun_mul hi).fun_div
      ((hasDerivAt_id' r).fun_pow 4) (by positivity))).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds hp] with x hx using h.centrifugal_eq hx
  · have hτ := h.range.1
    have h₁ : 0 < 2-r := by linarith [hr.2]
    have h₂ : 0 < 4-3*r := by linarith [hr.2]
    have h₃ := sub_pos.mpr hr.1
    unfold d
    positivity

theorem middle (hr : r ∈ Icc (5/4:ℝ) 6) : 1/900 ≤ centrifugal e r := by
  have hp : 0 < r := by linarith [hr.1]
  have h₁ : 1/5 ≤ 1 - 1/r := by field_simp; linarith [hr.1]
  have h₂ : 1/5 ≤ 1 - (1-τ)/r := by field_simp; linarith [hr.1,h.range.1]
  rw [centrifugal,h.lapse,one_mul,h.metric,Layer.RN,le_div_iff₀ (sq_pos_of_pos hp)]
  exact le_trans (by linarith [pow_le_pow_left₀ hp.le hr.2 2])
    (mul_le_mul h₁ h₂ (by norm_num) (by linarith))

theorem turning (hw : 0 < w) (hΛ : 2 ≤ Λ) (hs : w^2 ≤ Λ/10000) :
    ∃ L R, Turning e Λ w L R := by
  have hp : 0 ≤ Λ := by linarith
  have hc : ContinuousOn (fun r => centrifugal e r*Λ) (Icc 1 (5/4)) := by
    have ha := e.cA.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    have hf := e.cf.mono (Icc_subset_Ici_self : Icc (1:ℝ) (5/4) ⊆ Ici 1)
    exact ((ha.mul (ha.mul hf)).div (continuousOn_id.pow 2)
      (fun r hr => (pow_pos (zero_lt_one.trans_le hr.1) _).ne')).mul_const _
  have hm (r : ℝ) (hr : r ∈ Icc (5/4:ℝ) 6) : w^2 ≤ centrifugal e r*Λ := by
    linarith only [hs,hp,mul_le_mul_of_nonneg_right (h.middle hr) hp]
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
    fun _ hr => (h.decrease hr hp).choose_spec.1.continuousAt.continuousWithinAt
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
  · exact fun _ hr => h.increase ⟨hr.1,hr.2.trans hL.2⟩
  · exact fun _ hr => h.decrease (hR₆.trans hr) hp
  · exact fun _ hr => le_trans (by positivity) (h.tail_bounds (hR₆.trans hr) hp).1
  · intro r hr
    rcases le_total (5/4) r with hh|hh
    · exact hm r ⟨hh,hr.2⟩
    have hu := Transfer.mono_of_deriv (convex_Ioc _ _)
      (fun _ ht => h.increase ht)
    exact hLe.ge.trans (mul_le_mul_of_nonneg_right
      (hu ⟨hL₀,hL.2⟩ ⟨hL₀.trans_le hr.1,hh⟩ hr.1) hp)
  · intro r hr
    have hu := Transfer.anti_of_deriv (convex_Ici _) (fun _ ht => h.decrease ht hp)
    exact hRe.ge.trans (hu hr.1 (hr.1.trans hr.2) hr.2)

end Model

end HawkingRadiation.Charged
