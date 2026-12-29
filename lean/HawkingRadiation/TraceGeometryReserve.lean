import HawkingRadiation.WarmPrimitive

/-! # Integrated radial speed and the two geometric defects

The reserve plus the accumulated speed integral is nonincreasing. Its
slope separates the two defects pointwise. Saturation of the bound at
infinity therefore forces both defects to vanish throughout the exterior.
No decay assumption on radial pressure enters the argument.
-/

noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

private lemma trace_speed_cont (e : Exterior) :
    ContinuousOn (fun r => e.g r / r^2) (Ici 1) :=
  (e.cA.mul e.cf).div (continuousOn_id.pow 2)
    (fun _ hx => (sq_pos_of_pos (zero_lt_one.trans_le (mem_Ici.mp hx))).ne')

theorem integrated_speed_majorant (e : Exterior) :
    ∀ᵐ r ∂volume.restrict (Ioi 1), ‖e.g r / r^2‖ ≤ r ^ (-2 : ℝ) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  have hr₀ := zero_lt_one.trans (mem_Ioi.mp hr)
  have hg := e.speed_bounds hr
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hg.1.le (sq_nonneg _)),
    Real.rpow_neg hr₀.le, Real.rpow_two, ← one_div]
  exact div_le_div_of_nonneg_right (hg.2.1.trans (e.f_lt_one (mem_Ioi.mp hr).le).le)
    (sq_nonneg _)

theorem integrated_speed_integrable (e : Exterior) :
    IntegrableOn (fun r => e.g r / r^2) (Ioi 1) :=
  Integrable.mono'
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one)
    (((trace_speed_cont e).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (integrated_speed_majorant e)

/-- The exact derivative underlying the reserve estimate. -/
theorem trace_reserve_deriv (e : Exterior) {r : ℝ} (hr : 1 < r) :
    HasDerivAt (reserve e)
      (-(e.g r/r^2) - e.A r*(e.V r+(r-1-e.f r)*e.U r)/(3*r^2)) r := by
  have hr₀ := zero_lt_one.trans hr
  have hf := e.f_pos hr
  have hq := (e.dA hr).fun_mul (((e.dP hr).const_mul 2).const_add 1)
  have ht := (((e.dg hr).div_const 2).fun_add (hq.div_const 6)).fun_add ((e.dA hr).div_const 3)
  refine ((ht.fun_div (hasDerivAt_id' r) hr₀.ne').fun_add
    (((e.dA hr).const_sub 1).div_const 3)).congr_deriv ?_
  unfold Exterior.g Exterior.U Exterior.V
  field_simp
  ring

private def traceBudget (e : Exterior) (r : ℝ) : ℝ :=
  reserve e r + ∫ x in (1 : ℝ)..r, e.g x / x^2

private lemma trace_budget_deriv (e : Exterior) {r : ℝ} (hr : 1 < r) :
    HasDerivAt (traceBudget e)
      (-(e.A r*(e.V r+(r-1-e.f r)*e.U r)/(3*r^2))) r := by
  have hc := trace_speed_cont e
  have hi := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)
    ((hc.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (hc.continuousAt (le_mem_nhds hr))
  exact ((trace_reserve_deriv e hr).fun_add hi).congr_deriv (by ring)

private lemma trace_strict_weight (e : Exterior) {r : ℝ} (hr : 1 < r) :
    0 < r-1-e.f r := by
  have hr₀ := zero_lt_one.trans hr
  have hh := e.f_upper hr.le
  rw [le_sub_comm, div_le_iff₀ hr₀] at hh
  apply pos_of_mul_pos_right _ hr₀.le
  nlinarith only [hh, sq_pos_of_pos (sub_pos.mpr hr)]

private lemma trace_budget_anti (e : Exterior) : AntitoneOn (traceBudget e) (Ici 1) := by
  intro x hx y hy hxy
  have hi := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 1) (b := y) (f := fun r => e.g r / r^2)
    (by rw [uIcc_of_le hy]; exact ((trace_speed_cont e).mono Icc_subset_Ici_self).integrableOn_Icc)
  rw [uIcc_of_le hy] at hi
  have hc : ContinuousOn (traceBudget e) (Icc 1 y) :=
    ((reserve_cont e).mono Icc_subset_Ici_self).add hi
  have hm : AntitoneOn (traceBudget e) (Icc 1 y) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hc
    · rw [interior_Icc]
      exact fun _ hr => (trace_budget_deriv e hr.1).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro r hr
      rw [(trace_budget_deriv e hr.1).deriv]
      have ht := trace_strict_weight e hr.1
      have hu := e.U_nonneg hr.1
      have hv := e.V_nonneg hr.1.le
      have ha := e.A_pos hr.1.le
      exact neg_nonpos.mpr (by positivity)
  exact hm ⟨hx,hxy⟩ ⟨hy,le_rfl⟩ hxy

private lemma trace_budget_start (e : Exterior) : traceBudget e 1 = (2+e.τ)/6 := by
  simp [traceBudget, reserve_start]

private lemma integrated_speed_le_budget (e : Exterior) {r : ℝ} (hr : 1 ≤ r) :
    (∫ x in Ioi 1, e.g x / x^2) ≤ traceBudget e r := by
  apply le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi 1 (integrated_speed_integrable e) tendsto_id)
  filter_upwards [eventually_ge_atTop r] with b hb
  exact (le_add_of_nonneg_left (reserve_nonneg e (hr.trans hb))).trans
    (trace_budget_anti e hr (hr.trans hb) hb)

/-- Sharp integrated speed bound, valid at every admissible temperature. -/
theorem integrated_speed (e : Exterior) :
    (∫ r in Ioi 1, e.g r / r^2) ≤ (2+e.τ)/6 :=
  (integrated_speed_le_budget e le_rfl).trans_eq (trace_budget_start e)

/-- Equality leaves no room for either positive defect, even locally. -/
theorem integrated_speed_saturation (e : Exterior)
    (he : (∫ r in Ioi 1, e.g r / r^2) = (2+e.τ)/6) {r : ℝ} (hr : 1 < r) :
    e.U r = 0 ∧ e.V r = 0 := by
  have hc : traceBudget e =ᶠ[𝓝 r] fun _ => (2+e.τ)/6 := by
    filter_upwards [le_mem_nhds hr] with x hx
    exact le_antisymm ((trace_budget_anti e (mem_Ici.mpr le_rfl) hx hx).trans_eq (trace_budget_start e))
      (he.symm.trans_le (integrated_speed_le_budget e hx))
  have hz := (trace_budget_deriv e hr).unique
    ((hasDerivAt_const _ _).congr_of_eventuallyEq hc)
  have hu := e.U_nonneg hr
  have hv := e.V_nonneg hr.le
  have ht := trace_strict_weight e hr
  have ha := e.A_pos hr.le
  have hr₀ := zero_lt_one.trans hr
  rw [neg_eq_zero, div_eq_zero_iff, or_iff_left (by positivity : 3*r^2 ≠ 0),
    mul_eq_zero, or_iff_right ha.ne'] at hz
  have hV : e.V r = 0 := le_antisymm (by linarith [mul_nonneg ht.le hu]) hv
  rw [hV, zero_add, mul_eq_zero, or_iff_right ht.ne'] at hz
  exact ⟨hz, hV⟩

/-- Beyond radius four the coefficient of the lapse derivative in
the reserve loss is at least three sixteenths. -/
private lemma trace_outer_anti (e : Exterior) :
    AntitoneOn (fun r => traceBudget e r + 3/16 * e.A r) (Ici 4) := by
  have hd (r : ℝ) (hr : 4 ≤ r) :
      HasDerivAt (fun x => traceBudget e x + 3/16 * e.A x)
        (-(e.A r*(e.V r+(r-1-e.f r-9*r/16)*e.U r)/(3*r^2))) r := by
    have hr₁ : 1 < r := by linarith
    have hr₀ := zero_lt_one.trans hr₁
    refine ((trace_budget_deriv e hr₁).fun_add ((e.dA hr₁).const_mul (3/16))).congr_deriv ?_
    unfold Exterior.U
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ici 4)
    (fun r hr => (hd r hr).continuousAt.continuousWithinAt)
  · exact fun r hr => (hd r (interior_subset hr)).differentiableAt.differentiableWithinAt
  intro r hr
  have hr₄ : 4 ≤ r := interior_subset hr
  have hr₁ : 1 < r := by linarith
  have hr₀ := zero_lt_one.trans hr₁
  rw [(hd r hr₄).deriv]
  have hw : 0 ≤ r-1-e.f r-9*r/16 := by
    have hh := e.f_upper hr₁.le
    rw [le_sub_comm, div_le_iff₀ hr₀] at hh
    apply nonneg_of_mul_nonneg_right _ hr₀
    nlinarith only [hh, mul_nonneg (sub_nonneg.mpr hr₄) (by linarith : 0 ≤ 7*r-4)]
  have ha := e.A_pos hr₁.le
  have hu := e.U_nonneg hr₁
  have hv := e.V_nonneg hr₁.le
  exact neg_nonpos.mpr (by positivity)

/-- The integrated speed pays for all lapse growth from radius four to infinity. -/
theorem integrated_speed_lapse (e : Exterior) :
    (∫ r in Ioi 1, e.g r / r^2) + 3/16 * (1-e.A 4) ≤ (2+e.τ)/6 := by
  have h₄ : (1 : ℝ) ≤ 4 := by norm_num
  have hh : (∫ r in Ioi 1, e.g r / r^2) + 3/16 * 1 ≤ traceBudget e 4 + 3/16 * e.A 4 := by
    apply le_of_tendsto
      ((intervalIntegral_tendsto_integral_Ioi 1 (integrated_speed_integrable e) tendsto_id).add
        (e.normalized.const_mul (3/16)))
    filter_upwards [eventually_ge_atTop (4 : ℝ)] with b hb
    exact (add_le_add_left (le_add_of_nonneg_left (reserve_nonneg e (h₄.trans hb))) _).trans
      (trace_outer_anti e (mem_Ici.mpr le_rfl) hb hb)
  have ht := (trace_budget_anti e (mem_Ici.mpr le_rfl) h₄ h₄).trans_eq (trace_budget_start e)
  linarith

end HawkingRadiation.Uniform
