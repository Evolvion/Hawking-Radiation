import HawkingRadiation.InnerLoss

/-! # The finite radial interval in the energy balance -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density

variable {e : Exterior} {t u k ρ π₀ m q δ x z s B : ℝ} {r p : ℝ → ℝ}

theorem edge_integrable (hc : ContinuousOn p (Icc (101/100) ρ)) (t k : ℝ) :
    IntegrableOn (fun x => phase k x (t*p x)) (Ioc (101/100) ρ) := by
  have hh : ContinuousOn (fun x => phase k x (t*p x)) (Icc (101/100) ρ) := by
    unfold phase; fun_prop
  exact hh.integrableOn_Icc.mono_set Ioc_subset_Icc_self

theorem edge_bounds (hc : ContinuousOn p (Icc (101/100) ρ))
    (hρ : 101/100 ≤ ρ) (ht : 0 < t) (hk : 0 < k)
    (hb : ∀ x ∈ Icc (101/100) ρ, |p x| ≤ B) :
    edge ρ t k p ∈ Icc 0 (4*ρ^4*k^2*t^2*B^2) := by
  have hx : (0:ℝ) < 101/100 := by norm_num
  have hρ' := hx.trans_le hρ
  constructor
  · apply setIntegral_nonneg measurableSet_Ioc
    intro x h
    have := hx.trans h.1
    unfold phase
    positivity
  refine (setIntegral_mono_on (edge_integrable hc t k)
    (integrableOn_const (C := 4*ρ^3*(k*t*B)^2) measure_Ioc_lt_top.ne) measurableSet_Ioc ?_).trans ?_
  · intro x h
    have hp := hx.trans h.1
    have hh := abs_sin_le_abs (x := k*(t*p x))
    rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos ht] at hh
    have hh' : |sin (k*(t*p x))| ≤ k*t*B := by
      linarith only [hh,mul_le_mul_of_nonneg_left (hb x (Ioc_subset_Icc_self h)) (mul_pos hk ht).le]
    have hu := pow_le_pow_left₀ (abs_nonneg _) hh' 2
    rw [sq_abs] at hu
    exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le h.2 3) (by norm_num))
      hu (sq_nonneg _) (by positivity)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hρ,smul_eq_mul]
  linarith only [show 0 ≤ ρ^3*(k*t*B)^2 by positivity]

namespace Setup

variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem edge_bound : edge ρ t k (harmonic ρ π₀ e) ∈ Icc 0 (16*q^10*t^2) := by
  have hi := edge_bounds (harmonic_cont e π₀ h.wall) h.wall_le h.core.pos h.freq.1
    (fun _ hx => h.harmonic_le hx)
  have hk := h.freq.1
  have hp := h.pos
  have hρ : 0 < ρ := by linarith only [h.wall]
  refine ⟨hi.1,hi.2.trans ?_⟩
  have hg : 4*ρ^4*k^2*t^2*(2*q^2)^2 ≤ 4*q^4*q^2*t^2*(2*q^2)^2 := by
    gcongr; exact h.limit; exact h.freq.2
  exact hg.trans_eq (by ring)

theorem whole_bound : whole ρ t u k r (speed e t r) (harmonic ρ π₀ e) ∈ Icc 0 (21*q^10*t) := by
  have hi := K_bounds h.core h.freq h.one
  have hp := h.pos
  have ht := h.core.pos
  unfold whole
  refine ⟨add_nonneg hi.1 h.edge_bound.1,?_⟩
  linarith only [hi.2,h.edge_bound.2,mul_le_mul_of_nonneg_left h.cost (sq_nonneg q),
    mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^10*t by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 3 ≤ 10)) ht.le]

theorem edge_error :
    |w.edgeCost - edge ρ t k (harmonic ρ π₀ e)| ≤ 308*q^18*t^2*(t+δ) := by
  have hk := h.freq.1
  have ht := h.core.pos
  have hd := h.rate.1
  have hp := h.pos
  have hρ : 0 < ρ := by linarith only [h.wall]
  have hc : ContinuousOn (fun x => 4*x^3*w.V x^2) (Icc (101/100) ρ) :=
    (continuousOn_const.mul (continuousOn_id.pow 3)).mul
      ((show ContinuousOn w.V (Icc (101/100) ρ) from fun _ hz =>
        (w.dV _ (h.param_bound hz).2.2).continuousAt.continuousWithinAt).pow 2)
  rw [Row.edgeCost,edge,← integral_sub (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (edge_integrable (harmonic_cont e π₀ h.wall) t k),← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    (integrableOn_const (C := 308*q^17*t^2*(t+δ)) measure_Ioc_lt_top.ne) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' := Ioc_subset_Icc_self hx
    let a := k*(t*harmonic ρ π₀ e x)
    have hx₀ := zero_lt_one.trans (h.param_bound hx').2.2
    have ha : |sin a| ≤ 2*q^3*t := by
      refine abs_sin_le_abs.trans ?_
      unfold a
      rw [abs_mul,abs_mul,abs_of_pos hk,abs_of_pos ht]
      exact (mul_le_mul h.freq.2 (mul_le_mul_of_nonneg_left (h.harmonic_le hx') ht.le)
        (by positivity) hp.le).trans_eq (by ring)
    have he : |w.V x-sin a| ≤ 11*q^11*t*(t+δ) := by
      linarith only [h.launchV_sin w hx',
        mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by norm_num : (11:ℕ) ≠ 0)) (mul_nonneg ht.le hd),
        show 0 ≤ q^11*t*δ by positivity]
    have hf : |w.V x+sin a| ≤ 7*q^3*t := by
      linarith only [abs_add_le (w.V x) (sin a),ha,h.launchV w hx']
    have hg : 4*x^3 ≤ 4*q^3 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx₀.le (hx.2.trans h.limit) 3) (by norm_num)
    rw [Real.norm_eq_abs,Inner.phase,← mul_sub,sq_sub_sq,abs_mul,
      abs_mul (w.V x+sin _),
      abs_of_nonneg (by positivity : 0 ≤ 4*x^3)]
    exact (mul_le_mul hg (mul_le_mul hf he (abs_nonneg _) (by positivity))
      (by positivity) (by positivity)).trans_eq (by ring)
  rw [setIntegral_const,Real.volume_real_Ioc_of_le h.wall_le,smul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (show ρ-101/100 ≤ q by linarith only [h.limit])
    (show 0 ≤ q^17*t^2*(t+δ) by positivity)]

end Setup

end HawkingRadiation.Inner
