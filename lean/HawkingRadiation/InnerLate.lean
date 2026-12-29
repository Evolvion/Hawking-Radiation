import HawkingRadiation.InnerHarmonic

/-! # The optical end, uniformly up to the horizon

The second coordinate r²V removes the long-range phase error. Its
attenuation measure is finite and has mass at most twice the budget.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

variable {e : Exterior} {t u k ρ π₀ m q δ x z s : ℝ} {r : ℝ → ℝ}

namespace Setup
variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem late_mass (hs : 1 ≤ s) : r s-1 ≤ q*t := by
  have hh := budget_tail h.core (h.core.start.2.trans hs)
  rw [Density.weight,min_eq_left (one_le_pow₀ hs),one_mul] at hh
  exact hh.trans h.cost

theorem dC (hz : 1 < z) :
    HasDerivAt (fun s => r s ^ 2 * w.V (r s))
      (k*w.A (r z)-2*r z*w.V (r z)*speed e t r z) z := by
  have hh := h.core.start.2.trans_lt hz
  have hx := (h.on_path hh.le).1
  have ha := e.A_pos hx.le
  have hg := (e.speed_bounds hx).1
  have ht := h.core.pos
  have hr := zero_lt_one.trans hx
  have hd := h.core.ode z hh hz.ne'
  apply ((hd.fun_pow 2).fun_mul ((w.dV _ hx).comp z hd)).congr_deriv
  simp only [Function.comp_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one,speed,jac,not_le.mpr hz,
    ite_false,Exterior.Dcore,Exterior.potential]
  field_simp
  ring

theorem dA_late (hz : 1 < z) :
    HasDerivAt (fun s => w.A (r s)) (-k*(r z^2*w.V (r z))) z := by
  have hh := h.core.start.2.trans_lt hz
  have hx := (h.on_path hh.le).1
  have ha := e.A_pos hx.le
  have hg := (e.speed_bounds hx).1
  have ht := h.core.pos
  have hr := zero_lt_one.trans hx
  apply ((w.dA _ hx).comp z (h.core.ode z hh hz.ne')).congr_deriv
  simp only [speed,jac,not_le.mpr hz,ite_false,Exterior.Dcore,Exterior.potential]
  field_simp

theorem late_identity (θ : ℝ) (hs : 1 ≤ s) :
    rotate k θ s (w.A (r s)) (r s ^ 2*w.V (r s)) =
      rotate k θ 1 (w.A (r 1)) (r 1 ^ 2*w.V (r 1)) -
      ∫ z in Ioc 1 s, 2*r z*w.V (r z)*cos (θ-k*z)*speed e t r z := by
  have ha := h.ca w
  have hv := h.cv w
  have hr := h.core.cont
  have hc : ContinuousOn (fun z => 2*r z*w.V (r z)*cos (θ-k*z)) (Ici u) := by fun_prop
  have hm : ContinuousOn (fun z => rotate k θ z (w.A (r z)) (r z^2*w.V (r z))) (Ici u) := by
    unfold rotate
    fun_prop
  have sub : Icc 1 s ⊆ Ici u := fun _ hz => h.core.start.2.trans hz.1
  have hi := IntegrableOn.continuousOn_mul_of_subset (hc.mono sub)
    ((h.core.exact_mass h.core.start.2).1.mono_set Ioc_subset_Ioi_self)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs (hm.neg.mono sub)
    (fun z hz => by
      apply ((drotate (k := k) θ (h.dA_late w hz.1) (h.dC w hz.1)).neg).congr_deriv
      ring)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr hi)
  rw [intervalIntegral.integral_of_le hs] at he
  simp only [Pi.neg_apply] at he
  linarith only [he]

theorem late_change (hs : 1 ≤ s) : |r s^2*w.V (r s)-w.V (r s)| ≤ 6*q*t := by
  have hz := h.core.start.2.trans hs
  have hv := (w.bound (h.on_path hz) h.energy).2
  have hr := h.core.region s hz
  rw [← sub_one_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hr.1.le))]
  apply (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (one_le_pow₀ hr.1.le))).trans
  nlinarith only [h.late_mass hs,hr.1,hr.2,mul_nonneg (sub_nonneg.mpr hr.1.le) (sub_nonneg.mpr hr.2)]

theorem late_source (θ : ℝ) (hs : 1 ≤ s) : |2*r s*w.V (r s)*cos (θ-k*s)| ≤ 5 := by
  have hz := h.core.start.2.trans hs
  have hv := (w.bound (h.on_path hz) h.energy).2
  have hr := h.core.region s hz
  rw [abs_mul,abs_mul,abs_of_nonneg (by linarith [hr.1] : 0 ≤ 2*r s)]
  exact (mul_le_of_le_one_right (by have := abs_nonneg (w.V (r s)); nlinarith [hr.1])
    (abs_cos_le_one _)).trans (by nlinarith [hr.1,hr.2])

theorem late_V (hs : 1 ≤ s) :
    |w.V (r s)-sin (k*s)| ≤ 300*q^11*t := by
  have hi := h.core.exact_mass h.core.start.2
  have hg : |∫ z in Ioc 1 s, 2*r z*w.V (r z)*cos (k*s-k*z)*speed e t r z| ≤ 5*(q*t) := by
    rw [← Real.norm_eq_abs]
    have hl : IntegrableOn (fun z => 5*speed e t r z) (Ioi 1) := hi.1.const_mul 5
    have hu := hl.mono_set (show Ioc (1:ℝ) s ⊆ Ioi 1 from Ioc_subset_Ioi_self)
    refine (norm_integral_le_of_norm_le hu ?_).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      have hp := h.core.speed_pos (h.core.start.2.trans hz.1.le)
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
      exact mul_le_mul_of_nonneg_right (h.late_source w _ hz.1.le) hp.le
    refine (setIntegral_mono_set hl ?_ (Eventually.of_forall fun _ hz => Ioc_subset_Ioi_self hz)).trans ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
      exact mul_nonneg (by norm_num) (h.core.speed_pos (h.core.start.2.trans (le_of_lt hz))).le
    rw [integral_const_mul,← Density.tail,hi.2]
    exact mul_le_mul_of_nonneg_left (h.late_mass le_rfl) (by norm_num)
  have he := h.late_identity w (k*s) hs
  rw [rotate_V] at he
  have hu := abs_sub (rotate k (k*s) 1 (w.A (r 1)) (r 1^2*w.V (r 1)))
    (∫ z in Ioc 1 s, 2*r z*w.V (r z)*cos (k*s-k*z)*speed e t r z)
  rw [← he] at hu
  have hb : (1:ℝ) ∈ Icc u 1 := ⟨h.core.start.2,le_rfl⟩
  have hp := h.pos
  have ht := h.core.pos
  have h₀ := abs_sub_le (w.V (r s)) (r s^2*w.V (r s)) (sin (k*s))
  rw [abs_sub_comm (w.V _) (r s^2*w.V (r s))] at h₀
  linarith only [hg,hu,h₀,h.late_change w hs,h.late_change w le_rfl,
    rotate_bound k (k*s) 1 (w.A (r 1)) (r 1^2*w.V (r 1)),
    abs_sub_le (r 1^2*w.V (r 1)) (w.V (r 1)) (sin (k*1)),h.early_A w hb,h.early_V w hb,
    mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^11*t by positivity),
    mul_le_mul_of_nonneg_left h.rate.2 (show 0 ≤ q*t by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 5 ≤ 11)) ht.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 11)) ht.le,
    mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by norm_num : (11:ℕ) ≠ 0)) ht.le,
    show 0 ≤ q^11*t by positivity]

end Setup

namespace Setup
variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem error (hs : u ≤ s) :
    |w.V (r s)-sin (k*s)| ≤ 300*q^11*t*ramp s + q*t*δ := by
  have ht := h.core.pos
  have hp := h.pos
  unfold ramp
  rcases le_total 1 s with hw|hw
  · rw [min_eq_left hw,mul_one]
    exact (h.late_V w hw).trans (le_add_of_nonneg_right (by have := h.rate.1; positivity))
  rw [min_eq_right hw]
  have hs₀ := h.core.start.1.trans_le hs
  linarith only [h.early_V w ⟨hs,hw⟩,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 11)) (mul_pos ht hs₀).le,
    mul_le_mul_of_nonneg_left (h.time.trans hs) (show 0 ≤ q^11*t by positivity),
    show 0 ≤ q^11*t*s by positivity]

theorem V_ramp (hs : u ≤ s) :
    |w.V (r s)| + |sin (k*s)| ≤ 8*q^3*ramp s := by
  have hp := h.pos
  have hk := h.freq.1
  have hs₀ := h.core.start.1.trans_le hs
  unfold ramp
  rcases le_total 1 s with hw|hw
  · rw [min_eq_left hw]
    linarith only [(w.bound (h.on_path hs) h.energy).2,abs_sin_le_one (k*s),one_le_pow₀ h.one (n := 3)]
  rw [min_eq_right hw]
  have hh := abs_sin_le_abs (x := k*s)
  rw [abs_of_pos (mul_pos hk hs₀)] at hh
  have hz : k ≤ q^3 := h.freq.2.trans (le_self_pow₀ h.one (by norm_num))
  linarith only [h.V_small w ⟨hs,hw⟩,hh,mul_le_mul_of_nonneg_right hz hs₀.le]

end Setup

end HawkingRadiation.Inner
