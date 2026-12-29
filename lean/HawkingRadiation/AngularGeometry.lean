import HawkingRadiation.AngularRadial

/-! # Charged core and vacuum tail of the smooth comparison family

Only the mass upper bound and the lapse lower bound are needed in
the intervening matter region. -/
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

structure Matched (e : Exterior) (α δ μ : ℝ) : Prop where
  positive : 0 < α
  floor : α ≤ e.A 1
  mass : μ ∈ Icc (0:ℝ) 2
  charge : δ ∈ Ioc (0:ℝ) (1/4)
  temperature : e.τ = δ*e.A 1
  core : ∀ r ∈ Icc (1:ℝ) 3, e.f r = Layer.RN δ r ∧ e.A r = e.A 1
  tail : ∀ r, 6 ≤ r → e.f r = 1-μ/r ∧ e.A r = 1

theorem reference_matching : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    ∃ δ μ, Matched (reference τ) (AStar/2) δ μ := by
  obtain ⟨K,hK,hs⟩ := reference_rates (ρ := 6) le_rfl
  have ht : Tendsto (fun τ : ℝ => K*τ^2) (𝓝[>] 0) (𝓝 0) := by
    have hu : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hu.pow 2).const_mul K
  filter_upwards [Layer.parameter_spec lStar_mem,hs,
    ht.eventually_lt_const (half_pos AStar_pos),
    ht.eventually_lt_const (sub_pos.mpr muStar_lt_two),self_mem_nhdsWithin]
    with τ hp hr ha hm ht'
  let d := Layer.parameter lStar_mem τ
  let e := Layer.exterior lStar_mem hp.1
  have he : reference τ = e := Layer.family_eq lStar_mem hp.1
  rw [he] at hr ⊢
  have hc (r : ℝ) (hr : r ∈ Icc (1:ℝ) 3) : e.f r = Layer.RN d r ∧ e.A r = e.A 1 := by
    have hh := Layer.core_region lStar_mem hp.1 (zero_lt_one.trans_le hr.1) hr.2
    exact ⟨hh.1,hh.2.1.trans (Layer.core_region lStar_mem hp.1
      zero_lt_one (by norm_num)).2.1.symm⟩
  have hμ : e.Mg 6 = Layer.B lStar d 1 := Layer.exterior_mass lStar_mem hp.1 le_rfl
  have hμ' := (e.mass_ge_one (r := 6) (by norm_num)).trans (e.M_le_Mg (by norm_num))
  have hx : 0 ≤ muStar*τ/(2*AStar) :=
    div_nonneg (mul_nonneg muStar_pos.le (le_of_lt ht')) (by have := AStar_pos; positivity)
  have hc' := (hc (101/100) (by norm_num)).2
  refine ⟨d,e.Mg 6,half_pos AStar_pos,?_,⟨by linarith,?_⟩,hp.1,?_,hc,?_⟩
  · linarith [(abs_le.mp hr.1).1]
  · have hh := (abs_le.mp hr.2).2
    simp only [div_eq_mul_inv] at hh hx
    linarith
  · have hh : e.A 1 = Layer.A lStar d 0 :=
      (Layer.core_region lStar_mem hp.1 zero_lt_one (by norm_num)).2.1
    rw [hh]
    exact Layer.exterior_temperature lStar_mem hp.1
  · intro r hr
    rw [hμ]
    exact ⟨(Layer.vacuum_region lStar_mem hp.1 hr).1,
      (Layer.vacuum_region lStar_mem hp.1 hr).2.1⟩

variable {e : Exterior} {α δ μ r Λ w : ℝ}

namespace Matched
variable (h : Matched e α δ μ)
include h

theorem unit : α ≤ 1 := h.floor.trans (e.lapse_le_one le_rfl)

theorem speed_eq (hr : 6 ≤ r) : e.g r = 1-μ/r := by
  rw [Exterior.g,(h.tail r hr).1,(h.tail r hr).2,one_mul]

theorem speed_half (hr : 6 ≤ r) : 1/2 ≤ e.g r := by
  rw [h.speed_eq hr]
  have hp : 0 < r := by linarith
  have hu : μ/r ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [h.mass.2])
  linarith

theorem layer (hr : r ∈ Icc (5/4:ℝ) 6) : 1/25 ≤ e.f r := by
  have hp : 0 < r := by linarith [hr.1]
  rcases le_total r 3 with hx|hx
  · rw [(h.core r ⟨by linarith [hr.1],hx⟩).1,Layer.RN]
    have h₁ : 1/r ≤ 4/5 := (div_le_iff₀ hp).mpr (by linarith [hr.1])
    have h₂ : (1-δ)/r ≤ 4/5 := (div_le_iff₀ hp).mpr (by linarith [hr.1,h.charge.1])
    convert mul_le_mul (show 1/5 ≤ 1-1/r by linarith)
      (show 1/5 ≤ 1-(1-δ)/r by linarith) (by norm_num) (by linarith) using 1
    norm_num
  have hm := e.mass_mono (show r ∈ Ici (1:ℝ) by simp; linarith)
    (show (6:ℝ) ∈ Ici (1:ℝ) by norm_num) hr.2
  unfold Exterior.M at hm
  rw [(h.tail 6 le_rfl).1] at hm
  apply le_of_mul_le_mul_left _ hp
  linarith [h.mass.2]

theorem middle (hr : r ∈ Icc (5/4:ℝ) 6) : α^2/900 ≤ centrifugal e r := by
  have hp : 0 < r := by linarith [hr.1]
  have hA := h.floor.trans (e.lapse_mono (mem_Ici.mpr le_rfl)
    (mem_Ici.mpr (show 1 ≤ r by linarith [hr.1])) (by linarith [hr.1]))
  have hα := h.positive
  unfold centrifugal Exterior.g
  rw [← mul_assoc,← sq]
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul (pow_le_pow_left₀ hα.le hA 2) (h.layer hr)
      (by norm_num) (sq_nonneg _)) (sq_nonneg r))
  rw [le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hr.2 2) (sq_nonneg α)]

theorem charged (hr : r ∈ Icc (1:ℝ) 3) :
    centrifugal e r = e.A 1^2 * ((r-1)*(r-1+δ))/r^4 := by
  have hp := zero_lt_one.trans_le hr.1
  rw [centrifugal,Exterior.g,(h.core r hr).1,(h.core r hr).2,Layer.RN]
  field_simp
  ring

theorem increase (hr : r ∈ Ioc (1:ℝ) (5/4)) :
    ∃ d, HasDerivAt (centrifugal e) d r ∧ 0 < d := by
  have hp := zero_lt_one.trans hr.1
  let d := e.A 1^2*((2-r)*2*(r-1)+(4-3*r)*δ)/r^5
  have hd : HasDerivAt (fun s => e.A 1^2*((s-1)*(s-1+δ))/s^4) d r := by
    have hi := (hasDerivAt_id' r).sub_const 1
    refine (((hi.fun_mul (hi.add_const δ)).const_mul (e.A 1^2)).fun_div
      ((hasDerivAt_id' r).fun_pow 4) (pow_pos hp _).ne').congr_deriv ?_
    unfold d
    norm_num
    field_simp
    ring
  refine ⟨d,hd.congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [Ioo_mem_nhds hr.1 (show r < 3 by linarith [hr.2])] with s hs
    exact h.charged (Ioo_subset_Icc_self hs)
  · have hA := e.A_pos (r := 1) le_rfl
    have hδ := h.charge.1
    have h₂ : 0 < 2-r := by linarith [hr.2]
    have h₃ : 0 < 4-3*r := by linarith [hr.2]
    have h₄ := sub_pos.mpr hr.1
    unfold d
    positivity

theorem tail_deriv (hr : 6 ≤ r) : deriv e.g r = μ/r^2 := by
  have hp : 0 < r := by linarith
  have hd : HasDerivAt (fun s => 1-μ/s) (μ/r^2) r := by
    refine (((hasDerivAt_const r μ).fun_div (hasDerivAt_id' r) hp.ne').const_sub
      1).congr_deriv ?_
    ring
  have he := (e.dg (r := r) (by linarith)).differentiableAt.hasDerivAt
  have hh : HasDerivWithinAt e.g (μ/r^2) (Ici r) r :=
    hd.hasDerivWithinAt.congr (fun _ hs => h.speed_eq (hr.trans hs)) (h.speed_eq hr)
  exact (uniqueDiffWithinAt_Ici r).eq_deriv _ he.hasDerivWithinAt hh

theorem vacuum (hr : 6 ≤ r) (Λ : ℝ) :
    potential e Λ r = (1-μ/r)*(μ/r^3+Λ/r^2) := by
  rw [potential,h.tail_deriv hr,(h.tail r hr).2,h.speed_eq hr]
  ring

theorem vacuum_lower (hr : 6 ≤ r) (hΛ : 0 ≤ Λ) :
    Λ/(2*r^2) ≤ potential e Λ r := by
  have hp : 0 < r := by linarith
  have hμ := h.mass.1
  rw [h.vacuum hr,← h.speed_eq hr]
  convert mul_le_mul (h.speed_half hr)
    (le_add_of_nonneg_left (show 0 ≤ μ/r^3 by positivity) (a := Λ/r^2))
    (by positivity) (by linarith [h.speed_half hr]) using 1
  ring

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
  · filter_upwards [lt_mem_nhds hr] with s hs
    exact h.vacuum hs.le _
  · exact div_nonpos_of_nonpos_of_nonneg (add_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith [h.mass.2]))
      (mul_nonpos_of_nonneg_of_nonpos h.mass.1 (by linarith [h.mass.2]))) (by positivity)

end Matched
end HawkingRadiation.Angular
