import HawkingRadiation.MomentTerm

/-! # The reference first moment and the Jacobian on the late interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Moment
open Density HawkingRadiation.Inner

variable {e f : Exterior} {t u s A m B C : ℝ} {r R : ℝ → ℝ}

theorem first_tail (h : Core e t u r) (ht : t ≤ u)
    (hc : 0 < C) (hg : ∀ s ≥ u, speed e t r s ≤ C*t/s^2) :
    first u (speed e t r) ≤ 3*C*t*scaleLog t := by
  have hp := h.pos
  have hs := h.start.1
  have hu := h.start.2
  have hl : 1 ≤ scaleLog t := le_add_of_nonneg_right
    (log_nonneg ((one_le_div hp).mpr (ht.trans hu)))
  have hL : 1-log u ≤ scaleLog t := by
    unfold scaleLog
    rw [one_div,log_inv]
    linarith only [log_le_log hp ht]
  have hi := ramp_integrable h
  refine (integrate_bound hs hu (show 0 ≤ C*t by positivity)
    zero_le_one zero_le_one le_rfl hi.aemeasurable ?_).2.trans ?_
  · intro x hx
    have hh := hs.trans_le hx
    have hr := ramp_nonneg hh.le
    refine ⟨mul_nonneg hr (h.speed_pos hx).le,
      (mul_le_mul_of_nonneg_left (hg x hx) hr).trans ?_⟩
    rw [bound,zero_mul,zero_div,add_zero,← ramp_sq hh.le]
    rcases le_total x 1 with hx'|hx'
    · rw [ramp,min_eq_right hx']
      field_simp
      linarith
    rw [ramp,min_eq_left hx']
    field_simp
    linarith
  linarith only [mul_le_mul_of_nonneg_left hl (mul_pos hc hp).le,
    mul_le_mul_of_nonneg_left hL (mul_pos hc hp).le]

theorem jac_error (h : Core e t u r) (hs : 1 ≤ s) (hb : r 1-1 ≤ B*t) :
    |jac r s-1| ≤ 3*B*t := by
  have hu := h.start.2
  have hv := h.region s (hu.trans hs)
  have he := h.anti hu (hu.trans hs) hs
  have hl : 0 < r s := zero_lt_one.trans hv.1
  have h₁ : 0 ≤ B*t := (sub_nonneg.mpr (h.region 1 hu).1.le).trans hb
  have h₂ : (r s)^2 - 1 ≤ 3*(B*t) := by
    nlinarith only [hv.1,hv.2,he,hb,mul_nonneg (sub_nonneg.mpr hv.1.le)
      (show 0 ≤ 2-r s by linarith [hv.2])]
  unfold jac
  split
  · rw [sub_self,abs_zero,mul_assoc]
    positivity
  rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one (by positivity)).mpr
    (one_le_pow₀ hv.1.le))),neg_sub,show 1-1/r s^2=(r s^2-1)/r s^2 by field_simp]
  exact (div_le_self (sub_nonneg.mpr (one_le_pow₀ hv.1.le))
    (one_le_pow₀ hv.1.le)).trans (by linarith only [h₂])

theorem jac_difference (h : Core e t u r) (g : Core f t u R)
    (hb : Inner.budget u (speed e t r) ≤ B*t)
    (hc : tail (speed f t R) 1 ≤ C*t) (hs : 1 ≤ s) :
    |jac r s - jac R s| ≤ (3*B+3*C)*t := by
  have hh := budget_tail h h.start.2
  simp only [Density.weight,one_pow,min_self,one_mul] at hh
  rw [(g.exact_mass g.start.2).2] at hc
  have hx := abs_sub_le (jac r s) 1 (jac R s)
  rw [abs_sub_comm 1] at hx
  linarith only [hx,jac_error h hs (hh.trans hb),jac_error g hs hc]

structure Anchor (f : Exterior) (t u A m B : ℝ) (R : ℝ → ℝ) : Prop where
  core : Core f t u R
  charge : RN f
  lapse : 0 < A
  outer : A ≤ alpha f
  large : 1 ≤ B
  start : t ≤ u
  stop : u ≤ B*t
  coeff : m ∈ Ioc 0 (1/2)
  initial : m*u ≤ y f (101/100)

namespace Anchor

variable (a : Anchor f t u A m B R)
include a

theorem upper (hs : u ≤ s) : speed f t R s ≤ tailFactor A m*t/s^2 := by
  have ha := a.lapse
  have hm := a.coeff.1
  have ht := a.core.pos
  have hh := a.core.start.1.trans_le hs
  have hu := alpha_pos f
  refine (a.core.rn_speed a.charge a.coeff a.initial hs).trans ?_
  unfold tailFactor
  field_simp
  exact a.outer

theorem bound_linear :
    first u (speed f t R) ≤ 3*tailFactor A m*t*scaleLog t :=
  first_tail a.core a.start (tailFactor_pos a.lapse a.coeff.1) fun _ hx => a.upper hx

theorem bound_moment :
    moment u (speed f t R) ≤ (tailFactor A m)^2*t^2*scaleLog t := by
  have hh := a.core.tails a.charge a.coeff a.initial le_rfl a.lapse a.outer
    (le_refl (tailFactor A m))
  exact moment_bound (a.core.profile le_rfl (by norm_num : (1:ℝ)/100 ≤ 1))
    a.core.pos a.start a.core.start.2 (tailFactor_pos a.lapse a.coeff.1).le hh.1 hh.2

theorem mass : tail (speed f t R) 1 ≤ tailFactor A m*t := by
  have hh := a.core.tails a.charge a.coeff a.initial le_rfl a.lapse a.outer
    (le_refl (tailFactor A m))
  simpa only [div_one] using hh.1 1 a.core.start.2

theorem bound_power :
    |power u phaseMean (speed f t R)-leading f t| ≤ firstCost A m B*t^2*scaleLog t :=
  a.core.reference_first a.charge a.lapse a.outer a.large a.stop a.coeff a.initial a.start

end Anchor
end HawkingRadiation.Moment
