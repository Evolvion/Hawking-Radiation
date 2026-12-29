import HawkingRadiation.DensityReference
import HawkingRadiation.DensityMass

/-! # Exact optical mass and tail estimates from the radial equations -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e : Exterior} {t u s m ρ : ℝ} {r : ℝ → ℝ}

theorem Core.speed_pos (h : Core e t u r) (hs : u ≤ s) : 0 < speed e t r s := by
  have ht := h.pos
  have hr := (h.region s hs).1
  have ha := e.A_pos hr.le
  have hd := D_pos e hr
  have hj : 0 < jac r s := lt_of_lt_of_le (by norm_num) (h.jac_bounds hs).1
  unfold speed
  positivity

theorem Core.horizon (h : Core e t u r) : Tendsto r atTop (𝓝 1) := by
  refine tendsto_order.mpr ⟨?_,?_⟩
  · intro a ha
    filter_upwards [eventually_ge_atTop u] with s hs
    exact ha.trans (h.region s hs).1
  intro b hb
  by_cases hh : ∃ s ≥ u, r s < b
  · obtain ⟨s,hs,hh⟩ := hh
    filter_upwards [eventually_ge_atTop s] with z hz
    exact (h.anti hs (hs.trans hz) hz).trans_lt hh
  push Not at hh
  have hd : b ≤ 101/100 := (hh u le_rfl).trans (h.region u le_rfl).2
  have hc : ContinuousOn (fun x => e.Dcore x/(2*(t*e.A x))) (Icc b (101/100)) := by
    intro x hx
    have hr := hb.trans_le hx.1
    have ha := e.A_pos hr.le
    have ht := h.pos
    exact ((e.dDcore hr).continuousAt.div
      (continuousAt_const.mul (continuousAt_const.mul (e.dA hr).continuousAt))
      (show 2*(t*e.A x) ≠ 0 by positivity)).continuousWithinAt
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hd) hc
  let k := e.Dcore x/(2*(t*e.A x))
  have ht := h.pos
  have hk : 0 < k := by
    have hr := hb.trans_le hx.1
    have ha := e.A_pos hr.le
    have hp := D_pos e hr
    unfold k
    positivity
  have hs : u ≤ u+2/k := le_add_of_nonneg_right (by positivity)
  have hg : r (u+2/k)+k*(u+2/k) ≤ r u+k*u := by
    apply Density.anti (F := fun s => r s+k*s) hs
      ((h.cont.add (continuousOn_const.mul continuousOn_id)).mono Icc_subset_Ici_self)
    intro z hz hz'
    refine ⟨_,(h.ode z hz.1 hz').fun_add ((hasDerivAt_id' z).const_mul k),?_⟩
    rw [mul_one,neg_add_eq_sub,sub_nonpos]
    have hr := h.region z hz.1.le
    have ha := e.A_pos hr.1.le
    have hp := D_pos e hr.1
    apply (hmin (show r z ∈ Icc b (101/100) from ⟨hh z hz.1.le,hr.2⟩)).trans
    unfold speed
    have hj := (h.jac_bounds hz.1.le).1
    field_simp
    linarith
  rw [h.top, mul_add, mul_div_cancel₀ _ hk.ne'] at hg
  linarith only [hg,(h.region _ hs).1]

private theorem Core.early_mass (h : Core e t u r) (hs : u ≤ s) (hs' : s ≤ 1) :
    IntegrableOn (speed e t r) (Ioc s 1) ∧ (∫ x in Ioc s 1, speed e t r x) = r s-r 1 := by
  have hc : ContinuousOn (speed e t r) (Icc s 1) := by
    have hg : ContinuousOn (fun x => e.Dcore (r x)/(t*e.A (r x))) (Icc s 1) := by
      intro x hx
      have hh := hs.trans hx.1
      have hr := (h.region x hh).1
      have ha := e.A_pos hr.le
      have ht := h.pos
      exact ((e.dDcore hr).continuousAt.div (continuousAt_const.mul (e.dA hr).continuousAt)
        (show t*e.A (r x) ≠ 0 by positivity)).comp_continuousWithinAt
          ((h.cont x hh).mono (fun _ hz => hs.trans hz.1))
    exact hg.congr (by intro x hx; simp [speed,jac,hx.2])
  have hi := hc.intervalIntegrable_of_Icc hs' (μ := volume)
  have he : (∫ x in Ioc s 1, speed e t r x) = r s-r 1 := by
    rw [← intervalIntegral.integral_of_le hs']
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs'
      (h.cont.neg.mono (show Icc s 1 ⊆ Ici u from fun _ hx => hs.trans hx.1))
      (fun x hx => ((h.ode x (hs.trans_lt hx.1) hx.2.ne).neg.congr_deriv (neg_neg _))) hi
    simpa [sub_eq_add_neg,add_comm] using hh
  exact ⟨hi.1,he⟩

private theorem Core.late_mass (h : Core e t u r) (hs : 1 ≤ s) :
    IntegrableOn (speed e t r) (Ioi s) ∧ tail (speed e t r) s = r s - 1 := by
  have hh := h.start.2.trans hs
  have hd : ∀ x ∈ Ioi s, HasDerivAt (-r) (speed e t r x) x :=
    fun x hx => ((h.ode x (hh.trans_lt hx) (hs.trans_lt hx).ne').neg.congr_deriv (neg_neg _))
  have hg : ∀ x ∈ Ioi s, 0 ≤ speed e t r x :=
    fun x hx => (h.speed_pos (hh.trans (le_of_lt hx))).le
  have hc : ContinuousWithinAt (-r) (Ici s) s :=
    (h.cont.neg s hh).mono (Ici_subset_Ici.mpr hh)
  have hl := h.horizon.neg
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hg hl,by
    simpa [tail,sub_eq_add_neg,add_comm] using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hg hl⟩

theorem Core.exact_mass (h : Core e t u r) (hs : u ≤ s) :
    IntegrableOn (speed e t r) (Ioi s) ∧ tail (speed e t r) s = r s - 1 := by
  rcases le_total 1 s with hw|hw
  · exact h.late_mass hw
  obtain ⟨hi,he⟩ := h.early_mass hs hw
  obtain ⟨hj,hj'⟩ := h.late_mass (le_refl 1)
  unfold tail at *
  rw [← Ioc_union_Ioi_eq_Ioi hw, integrableOn_union,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hj, he, hj']
  exact ⟨⟨hi,hj⟩,by ring⟩

theorem Core.profile (h : Core e t u r) (hs : u ≤ s) (hρ : 1/100 ≤ ρ) :
    Profile s ρ (speed e t r) := by
  obtain ⟨hi,he⟩ := h.exact_mass hs
  exact ⟨hi, fun _ hx => (h.speed_pos (hs.trans hx.le)).le,
    by linarith only [he,(h.region s hs).2,hρ]⟩

theorem Core.rn_tail (h : Core e t u r) (hf : RN e)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : m*u ≤ y e (101/100)) (hs : u ≤ s) :
    tail (speed e t r) s ≤ t/(alpha e*(m*s)) := by
  have hp := alpha_pos e
  have ht := h.pos
  have hs' := h.start.1.trans_le hs
  have hm' := hm.1
  have hy := h.y_lower hf.toCharged hm.2 h₀ hs
  have hw := hf.exp_y h.scale (h.region s hs)
  have hz : 4*π*(m*s) ≤ 4*π*t/(alpha e*(r s-1)) := by
    linarith only [mul_le_mul_of_nonneg_left hy
      (show 0 ≤ 4*π by positivity),hw,add_one_le_exp (4*π*y e (r s))]
  rw [(h.exact_mass hs).2]
  have hx := sub_pos.mpr (h.region s hs).1
  field_simp at hz ⊢
  linarith only [hz]

theorem Core.rn_speed (h : Core e t u r) (hf : RN e)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : m*u ≤ y e (101/100)) (hs : u ≤ s) :
    speed e t r s ≤ 5*t / (alpha e*(m*s)^2) := by
  have hp := alpha_pos e
  have ht := h.pos
  have hs' := h.start.1.trans_le hs
  have hm' := hm.1
  have hy := h.y_lower hf.toCharged hm.2 h₀ hs
  have hw := W_pos (y_pos e (h.region s hs).1)
  have hz := (W_upper (y_pos e (h.region s hs).1)).trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hy 2))
  rw [h.speed_eq hs,hf.lapse _ (h.region s hs)]
  apply (div_le_div_of_nonneg_right ((mul_le_of_le_one_right
    (mul_pos ht hw).le (h.jac_bounds hs).2).trans (mul_le_mul_of_nonneg_left hz ht.le))
      hp.le).trans
  exact le_of_eq (by field_simp)

def tailFactor (a m : ℝ) := 5/(a*m^2)

theorem tailFactor_pos {a : ℝ} (ha : 0 < a) (hm : 0 < m) :
    0 < tailFactor a m := by unfold tailFactor; positivity

theorem Core.tails (h : Core e t u r) (hf : RN e)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : m*u ≤ y e (101/100)) (hs : u ≤ s)
    {a C : ℝ} (ha : 0 < a) (ha' : a ≤ alpha e) (hC : tailFactor a m ≤ C) :
    (∀ x ≥ s, tail (speed e t r) x ≤ C*t/x) ∧
    (∀ x > s, speed e t r x ≤ C*t/x^2) := by
  have hp := alpha_pos e
  have ht := h.pos
  have hm' := hm.1
  have hh (x : ℝ) (hx : s ≤ x) := h.start.1.trans_le (hs.trans hx)
  constructor
  · intro x hx
    have hu := hh x hx
    apply (h.rn_tail hf hm h₀ (hs.trans hx)).trans
    refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hC ht.le) hu.le)
    unfold tailFactor
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hm.2 ha.le,ha,ha']
  intro x hx
  have hu := hh x hx.le
  apply (h.rn_speed hf hm h₀ (hs.trans hx.le)).trans
  refine le_trans ?_ (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC ht.le) (sq_nonneg _))
  unfold tailFactor
  field_simp
  linarith only [ha']

end HawkingRadiation.Density
