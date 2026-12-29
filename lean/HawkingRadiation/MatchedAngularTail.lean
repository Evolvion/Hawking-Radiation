import HawkingRadiation.MatchedProfile
import HawkingRadiation.MatchedAngularCuts

/-! # The decreasing potential beyond twice the matching radius -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

/-- The angular energy below which both energy cuts exist. -/
def cutoff (α β b : ℝ) := min (α^2/200) (β/(8*b^2))

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}
variable (h : Profile e α β b δ μ)
include h

theorem cutoff_pos : 0 < cutoff α β b :=
  lt_min (by have := h.positive; positivity) (by have := h.lower; have := h.radius_pos; positivity)

theorem speed_eq (hr : b ≤ r) : e.g r = 1-μ/r := by
  rw [Exterior.g,(h.tail r hr).1,(h.tail r hr).2,one_mul]

theorem half_speed (hr : 2*b ≤ r) : 1/2 ≤ e.g r := by
  rw [speed_eq h (by linarith [h.radius])]
  rw [le_sub_comm,div_le_iff₀ (by linarith [h.radius] : 0 < r)]
  linarith [h.mass_lt]

theorem vac (ht : b < r) (Λ : ℝ) :
    potential e Λ r = (1-μ/r)*(μ/r^3+Λ/r^2) := by
  have hp := h.radius_pos.trans ht
  have hd : HasDerivAt e.g (μ/r^2) r := by
    refine (((hasDerivAt_const _ μ).fun_div (hasDerivAt_id' r) hp.ne').const_sub 1).congr_deriv
      (show -((0*r-μ*1)/r^2) = μ/r^2 by ring) |>.congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht] with s hs
    exact speed_eq h hs.le
  rw [potential,hd.deriv,(h.tail r ht.le).2,speed_eq h ht.le]
  ring

theorem vac_lower (hr : 2*b ≤ r) (hΛ : 0 ≤ Λ) : Λ/(2*r^2) ≤ potential e Λ r := by
  have hp : 0 < r := by linarith [h.radius]
  have hμ := h.mass_pos
  rw [vac h (by linarith [h.radius] : b < r),← speed_eq h (by linarith [h.radius])]
  convert mul_le_mul (half_speed h hr)
    (le_add_of_nonneg_left (show 0 ≤ μ/r^3 by positivity) (a := Λ/r^2))
    (by positivity) (by linarith [half_speed h hr]) using 1
  ring

theorem vac_deriv (hr : 2*b ≤ r) (hΛ : 0 ≤ Λ) :
    ∃ d, HasDerivAt (potential e Λ) d r ∧ d ≤ 0 := by
  have hp : 0 < r := by linarith [h.radius]
  let d := (Λ*r*(3*μ-2*r)+μ*(4*μ-3*r))/r^5
  have hd : HasDerivAt (fun s => (1-μ/s)*(μ/s^3+Λ/s^2)) d r := by
    have hi := hasDerivAt_id' r
    have hu := hasDerivAt_const r μ
    refine ((((hu.fun_div hi hp.ne').const_sub 1).fun_mul
      ((hu.fun_div (hi.fun_pow 3) (by positivity)).fun_add
        ((hasDerivAt_const r Λ).fun_div (hi.fun_pow 2) (by positivity))))).congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [lt_mem_nhds (show b < r by linarith [h.radius])] with s hs
    exact vac h hs _
  · exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h.mass_lt]))
      (mul_nonpos_of_nonneg_of_nonpos h.mass_pos.le (by linarith [h.mass_lt]))) (by positivity)

theorem vac_limit (Λ : ℝ) : Tendsto (potential e Λ) atTop (𝓝 0) := by
  have hx := (tendsto_const_nhds (x := μ)).div_atTop (tendsto_id (α := ℝ))
  have hy := (tendsto_const_nhds (x := μ)).div_atTop (tendsto_pow_atTop (by decide : 3 ≠ 0))
  have hz := (tendsto_const_nhds (x := Λ)).div_atTop (tendsto_pow_atTop (by decide : 2 ≠ 0))
  have hh := (hx.const_sub 1).mul (hy.add hz)
  rw [add_zero,mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop b] with r hr
  exact (vac h hr Λ).symm

theorem right_cut (hw : 0 < w) (hΛ : 0 ≤ Λ) (hs : w^2 ≤ cutoff α β b*Λ) :
    ∃ R, 2*b ≤ R ∧ potential e Λ R = w^2 ∧
      ∀ r ∈ Icc (2*b) R, w^2 ≤ potential e Λ r := by
  have hd := fun r (hr : r ∈ Ici (2*b)) => vac_deriv h hr hΛ
  have hm : AntitoneOn (potential e Λ) (Ici (2*b)) :=
    Transfer.anti_of_deriv (convex_Ici _) hd
  have hc : ContinuousOn (potential e Λ) (Ici (2*b)) :=
    fun r hr => (hd r hr).choose_spec.1.continuousAt.continuousWithinAt
  have hβ : β ≤ 1 := by
    have hh := h.middle b ⟨by linarith [h.radius],le_rfl⟩
    rw [(h.tail b le_rfl).2,one_mul] at hh
    exact hh.trans ((e.speed_bounds (by linarith [h.radius] : 1 < b)).2.1.trans
      (e.f_lt_one (by linarith [h.radius])).le)
  have he : w^2 ≤ potential e Λ (2*b) := by
    refine hs.trans ((mul_le_mul_of_nonneg_right (min_le_right _ _) hΛ).trans
      (le_trans ?_ (vac_lower h le_rfl hΛ)))
    have hh := h.radius_pos
    field_simp
    linarith only [mul_le_mul_of_nonneg_right hβ hΛ]
  obtain ⟨r,hr,hr'⟩ := ((eventually_ge_atTop (2*b)).and
    ((vac_limit h Λ).eventually_lt_const (sq_pos_of_pos hw))).exists
  obtain ⟨R,hR,hR'⟩ := intermediate_value_Icc' hr (hc.mono Icc_subset_Ici_self)
    (show w^2 ∈ Icc (potential e Λ r) (potential e Λ (2*b)) from ⟨hr'.le,he⟩)
  exact ⟨R,hR.1,hR',fun _ hx => hR'.ge.trans (hm hx.1 hR.1 hx.2)⟩

end Barrier
end HawkingRadiation.Matched
