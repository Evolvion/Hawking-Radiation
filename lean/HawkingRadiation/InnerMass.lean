import HawkingRadiation.InnerCost

/-! # Two moments of the mixed path -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density

variable {e : Exterior} {t u s b : ℝ} {r : ℝ → ℝ}

def ramp (s : ℝ) := min 1 s

def first (u : ℝ) (h : ℝ → ℝ) := ∫ s in Ioi u, ramp s*h s

theorem ramp_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ ramp s := le_min zero_le_one hs

theorem ramp_sq {s : ℝ} (hs : 0 ≤ s) : ramp s ^ 2 = Density.weight s := by
  unfold ramp Density.weight
  rcases le_total 1 s with h|h
  · rw [min_eq_left h,min_eq_left (one_le_pow₀ h),one_pow]
  rw [min_eq_right h,min_eq_right (pow_le_one₀ hs h)]

theorem ramp_integrable (h : Core e t u r) :
    IntegrableOn (fun s => ramp s * speed e t r s) (Ioi u) := by
  have hi := (h.exact_mass le_rfl).1
  have hc : Continuous ramp := continuous_const.min continuous_id
  apply Integrable.mono' hi (hc.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := (h.speed_pos (le_of_lt hs)).le
  rw [Pi.mul_apply,norm_of_nonneg (mul_nonneg (ramp_nonneg (h.start.1.trans hs).le) hp)]
  exact mul_le_of_le_one_left hp (min_le_left _ _)

theorem first_nonneg (h : Core e t u r) :
    0 ≤ first u (speed e t r) := setIntegral_nonneg measurableSet_Ioi fun _ hs =>
  mul_nonneg (ramp_nonneg (h.start.1.trans hs).le) (h.speed_pos (le_of_lt hs)).le

theorem first_bound (h : Core e t u r) (hb : 0 < b) :
    first u (speed e t r) ≤ b/100 + budget u (speed e t r)/b := by
  have hi := h.exact_mass le_rfl
  have hi' := weighted_integrable h
  have hh := (hi.1.const_mul b).add (hi'.div_const b)
  change Integrable (fun x => b*speed e t r x+Density.weight x*speed e t r x/b) _ at hh
  refine (setIntegral_mono_on (ramp_integrable h) hh measurableSet_Ioi ?_).trans ?_
  swap
  · rw [integral_add (hi.1.const_mul b) (hi'.div_const b),integral_const_mul,
      integral_div,← tail,hi.2,h.top,budget]
    exact le_of_eq (by ring)
  intro x hx
  have hw : ramp x ≤ b + Density.weight x / b := by
    rw [← ramp_sq (h.start.1.trans hx).le]
    field_simp
    nlinarith [sq_nonneg (ramp x-b)]
  exact (mul_le_mul_of_nonneg_right hw (h.speed_pos (le_of_lt hx)).le).trans_eq (by ring)

theorem budget_tail (h : Core e t u r) (hs : u ≤ s) :
    Density.weight s*(r s-1) ≤ budget u (speed e t r) := by
  have hi := h.exact_mass hs
  have hi' := weighted_integrable h
  rw [← hi.2,tail,← integral_const_mul]
  have h₀ : ∀ᵐ x ∂volume.restrict (Ioi u), 0 ≤ Density.weight x*speed e t r x :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
      mul_nonneg (Density.weight_nonneg _) (h.speed_pos (le_of_lt hx)).le
  refine (setIntegral_mono_on (hi.1.const_mul _) (hi'.mono_set (Ioi_subset_Ioi hs))
    measurableSet_Ioi ?_).trans (setIntegral_mono_set hi' h₀
      (Eventually.of_forall fun _ hx => Ioi_subset_Ioi hs hx))
  intro x hx
  exact mul_le_mul_of_nonneg_right (weight_mono (h.start.1.trans_le hs).le (le_of_lt hx))
    (h.speed_pos (hs.trans (le_of_lt hx))).le

theorem mass_identity (h : Core e t u r) (hb : b ∈ Icc u 1) :
    2*(∫ s in u..b, s*(r s-1)) =
      b^2*(r b - 1) - u^2*(1/100) + ∫ s in Ioc u b, Density.weight s*speed e t r s := by
  have hc := (h.cont.mono (show Icc u b ⊆ Ici u from Icc_subset_Ici_self))
  have hi : IntervalIntegrable (fun s => s*(r s-1)) volume u b :=
    (continuousOn_id.mul (hc.sub continuousOn_const)).intervalIntegrable_of_Icc hb.1
  have hj := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).mpr
    ((weighted_integrable h).mono_set Ioc_subset_Ioi_self)
  have he := (hi.const_mul 2).sub hj
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun s => s^2*(r s-1)) hb.1
    ((continuousOn_id.pow 2).mul (hc.sub continuousOn_const)) (fun s hs => by
      have hp := hs.2.trans_le hb.2
      apply (((hasDerivAt_id' s).fun_pow 2).fun_mul
        ((h.ode s hs.1 hp.ne).sub_const 1)).congr_deriv
      rw [Density.weight,min_eq_right (pow_le_one₀ (h.start.1.trans hs.1).le hp.le)]
      norm_num
      ring) he
  rw [intervalIntegral.integral_sub (hi.const_mul 2) hj,intervalIntegral.integral_const_mul,
    h.top,intervalIntegral.integral_of_le hb.1 (f := fun s => Density.weight s*speed e t r s)] at hd
  linarith only [hd]

theorem mass_bound (h : Core e t u r) (hb : b ∈ Icc u 1) :
    (∫ s in u..b, s*(r s-1)) ≤ budget u (speed e t r) := by
  have hh := budget_tail h hb.1
  rw [Density.weight,min_eq_right (pow_le_one₀ (h.start.1.trans_le hb.1).le hb.2)] at hh
  have hs : (∫ s in Ioc u b, Density.weight s*speed e t r s) ≤ budget u (speed e t r) := by
    apply setIntegral_mono_set (weighted_integrable h) _ (Eventually.of_forall
      fun _ hx => Ioc_subset_Ioi_self hx)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact mul_nonneg (Density.weight_nonneg _) (h.speed_pos (le_of_lt hx)).le
  linarith only [hh,hs,mass_identity h hb,sq_nonneg u]

end HawkingRadiation.Inner
