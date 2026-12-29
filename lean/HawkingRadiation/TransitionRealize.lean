import HawkingRadiation.TransitionRealizeExterior

/-! # Smooth physical realization of every nonnegative pair of directions

Each constructed exterior has the prescribed temperature and finite
mass. Its radial control is exactly ε c. The excess over ε d in the
tangential control is nonnegative and quadratic in ε.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response

namespace Realize.Direction.Small

variable {p : Direction} {ε r : ℝ} (h : p.Small ε)
include h

theorem pointwise_error (hr : 1 < r) :
    tangential h.exterior r - ε*p.d r ∈ Icc 0 (5*p.K*ε^2*p.c r) := by
  obtain ⟨hl,hu⟩ := h.excess hr
  rw [h.tangential_eq hr.le,← mul_sub]
  exact ⟨mul_nonneg h.positive.le hl,
    (mul_le_mul_of_nonneg_left hu h.positive.le).trans_eq (by ring)⟩

theorem integral_error :
    (∫ s in Icc p.a p.b, |tangential h.exterior s - ε*p.d s|) ≤
      (5*p.K*p.M*(p.b-p.a))*ε^2 := by
  have hh (s : ℝ) (hs : s ∈ uIoc p.a p.b) :
      ‖|tangential h.exterior s - ε*p.d s|‖ ≤ 5*p.K*ε^2*p.M := by
    rw [uIoc_of_le p.order.le] at hs
    have hc := (le_add_of_nonneg_right (p.pos s).2).trans (p.cap s ⟨hs.1.le,hs.2⟩)
    have hw := h.pointwise_error (p.start.trans hs.1)
    have hk := p.K_pos
    rw [Real.norm_eq_abs,abs_abs,abs_of_nonneg hw.1]
    exact hw.2.trans (mul_le_mul_of_nonneg_left hc (by positivity))
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le p.order.le]
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  exact (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans_eq
    (by rw [abs_of_pos (sub_pos.mpr p.order)]; ring)

end Realize.Direction.Small

theorem realize_controls {a b τ : ℝ} (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
    {c d : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hp : ∀ s, 0 ≤ c s ∧ 0 ≤ d s) (hs : ∀ s, s ∉ Icc a b → c s = 0 ∧ d s = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ), ∃ e : Exterior,
      Layer.Smooth e ∧ e.finiteMass ∧ Localized e a b ∧ e.τ = τ ∧
      (∀ s ∈ Ici (1:ℝ), radial e s = ε*c s) ∧
      (∫ s in Icc a b, |tangential e s - ε*d s|) ≤ C*ε^2 := by
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn
    (hc.continuous.add hd.continuous).continuousOn
  have hb (s : ℝ) (h : s ∈ Icc a b) : c s + d s ≤ |B|+1 := by
    have hu := hB s h
    rw [Pi.add_apply,Real.norm_eq_abs] at hu
    linarith only [hu,le_abs_self (c s+d s),le_abs_self B]
  let p : Realize.Direction := ⟨a,b,τ,c,d,|B|+1,ha,hab,hτ,hc,hd,hp,hs,by positivity,hb⟩
  have hk := p.K_pos
  have hm := p.cap_pos
  have ho := sub_pos.mpr p.order
  refine ⟨5*p.K*p.M*(p.b-p.a),by positivity,?_⟩
  filter_upwards [p.small] with ε he
  exact ⟨he.exterior,he.smooth,he.finite_mass,he.localized,he.temperature,
    fun _ h => he.radial_eq h,he.integral_error⟩

end HawkingRadiation.Response
