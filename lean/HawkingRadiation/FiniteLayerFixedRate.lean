import HawkingRadiation.FiniteLayerFixedBox
import Mathlib.Topology.MetricSpace.Contracting

/-! # The uniform contraction estimate for the charge map -/

open Filter Set Real MeasureTheory
open scoped NNReal
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data.Fixed

variable {p : Data} {B C : ℝ → ℝ} {D r : ℝ}

theorem H_diff (hB : Continuous B) (hC : Continuous C) (hD : 0 ≤ D)
    (h : ∀ x ∈ Icc 1 p.R, |B x-C x| ≤ D) (hr : r ∈ Icc 1 p.R) :
    |p.H B r - p.H C r| ≤ ((p.R-1)/p.a^2)*D := by
  have hh (x : ℝ) (hx : x ∈ uIoc 1 r) :
      ‖massSource p B x - massSource p C x‖ ≤ D := by
    rw [uIoc_of_le hr.1] at hx
    have hs : 1 ≤ x^2 := one_le_pow₀ hx.1.le
    have hz : 0 < x^2 := zero_lt_one.trans_le hs
    have he : massSource p B x - massSource p C x = p.A x^2 * ((C x - B x)/x^2) := by
      unfold massSource
      ring
    rw [he,Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg _),abs_div,abs_of_pos hz,
      abs_sub_comm]
    exact (mul_le_of_le_one_left (by positivity)
      (pow_le_one₀ (p.A_pos x).le (p.A_range x).2)).trans
      ((div_le_self (abs_nonneg _) hs).trans (h x ⟨hx.1.le,hx.2.trans hr.2⟩))
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr.1),
    intervalIntegral.integral_sub (mass_int p hB hr.1) (mass_int p hC hr.1)] at hi
  change |(∫ x in (1:ℝ)..r, massSource p B x)/p.A r^2 -
    (∫ x in (1:ℝ)..r, massSource p C x)/p.A r^2| ≤ _
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (p.A r)),div_mul_eq_mul_div]
  refine div_le_div₀ (mul_nonneg (sub_nonneg.mpr p.R_gt.le) hD) ?_ (sq_pos_of_pos p.apos)
    (pow_le_pow_left₀ p.apos.le (p.A_range r).1 2)
  rw [mul_comm _ D]
  exact hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right hr.2 _) hD)

theorem charge_diff (hB : Continuous B) (hC : Continuous C) (hD : 0 ≤ D)
    (h : ∀ x ∈ Icc 1 p.R, |B x-C x| ≤ D) (hr : r ∈ Icc 1 p.R) :
    ‖chargeSource p B r - chargeSource p C r‖ ≤ factor p*D*deriv p.A r := by
  have hp := zero_lt_one.trans_le hr.1
  have he : chargeSource p B r - chargeSource p C r =
      5*r*(p.H C r - p.H B r)*deriv p.A r := by
    unfold chargeSource
    ring
  rw [he, Real.norm_eq_abs,abs_mul,abs_of_nonneg (p.dA_nonneg r),abs_mul,
    abs_of_pos (by positivity : 0 < 5*r),abs_sub_comm]
  apply mul_le_mul_of_nonneg_right _ (p.dA_nonneg r)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 5))
    (H_diff hB hC hD h hr) (abs_nonneg _) (by have := p.R_pos; positivity)).trans_eq ?_
  unfold factor
  ring

def rate (p : Data) : ℝ≥0 := ⟨5*p.R*(p.R-1)*(1-p.a)/p.a^3, by
  have h₁ := p.R_pos
  have h₂ := sub_nonneg.mpr p.R_gt.le
  have h₃ := sub_nonneg.mpr p.a_le
  have h₄ := p.apos
  positivity⟩

theorem update_diff (hB : Continuous B) (hC : Continuous C) (hD : 0 ≤ D)
    (h : ∀ x ∈ Icc 1 p.R, |B x-C x| ≤ D) (hr : r ∈ Icc 1 p.R) :
    |p.update B r - p.update C r| ≤ rate p*D := by
  have hi : ‖∫ x in (1:ℝ)..r, chargeSource p B x - chargeSource p C x‖ ≤
      ∫ x in (1:ℝ)..r, factor p*D*deriv p.A x := by
    refine intervalIntegral.norm_integral_le_of_norm_le hr.1 (.of_forall ?_)
      ((p.deriv_smooth.continuous.intervalIntegrable _ _).const_mul _)
    intro x hx
    exact charge_diff hB hC hD h ⟨hx.1.le,hx.2.trans hr.2⟩
  rw [Real.norm_eq_abs,intervalIntegral.integral_sub (charge_int p hB hr.1)
    (charge_int p hC hr.1),intervalIntegral.integral_const_mul,integral_A] at hi
  unfold update
  rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (p.A_pos r)]
  have hp := mul_nonneg (factor_nonneg p) hD
  have hl := hi.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (p.A_range r).2 p.a) hp)
  refine (div_le_div₀ (mul_nonneg hp (sub_nonneg.mpr p.a_le)) hl p.apos
    (p.A_range r).1).trans_eq ?_
  change _ = 5*p.R*(p.R-1)*(1-p.a)/p.a^3 * D
  unfold factor
  ring

end HawkingRadiation.FiniteLayer.Data.Fixed
