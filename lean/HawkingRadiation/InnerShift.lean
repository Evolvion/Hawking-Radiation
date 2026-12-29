import HawkingRadiation.InnerLate

/-! # Isolating the small translation of the phase -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

variable {e : Exterior} {t u k ρ π₀ m q δ x z s : ℝ} {r : ℝ → ℝ}

namespace Setup
variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem drift : |m-k*t*π₀| ≤ 2*q^3*t := by
  have hp := h.pos
  have ht := h.core.pos
  linarith only [h.offset,mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^3*t by positivity),
    mul_le_mul_of_nonneg_left h.rate.2 (mul_pos hp ht).le,
    mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by norm_num : (3:ℕ) ≠ 0)) ht.le]

theorem launch_drift (hx : x ∈ Icc (101/100) ρ) :
    |w.V x - sin (k*(t*harmonic ρ π₀ e x)) - (m-k*t*π₀)| ≤ 10*q^11*t^2 := by
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have ha := h.phase.1
  let F (z : ℝ) := w.V z-sin (k*(t*harmonic ρ π₀ e z))
  have hu := ReferenceWave.varying (F := F) (C := 9*q^10*t^2) hx.2 fun z hz => by
    have hz' := (Icc_subset_Icc_left hx.1) hz
    have hr := (h.param_bound hz').2.2
    have hg := (e.speed_bounds hr).1
    have hz₀ := zero_lt_one.trans hr
    refine ⟨-(k*t*(w.A z-cos (k*(t*harmonic ρ π₀ e z)))/(e.g z*z^2)),?_,?_⟩
    · apply ((w.dV z hr).fun_sub (((dharmonic e π₀ (by linarith [h.wall]) hr).const_mul t).const_mul k).sin).congr_deriv
      field_simp
      ring
    rw [abs_neg,abs_div,abs_of_pos (by positivity : 0 < e.g z*z^2),abs_mul,
      abs_of_pos (mul_pos hk ht),div_le_iff₀ (by positivity)]
    have hi := mul_le_mul (mul_le_mul_of_nonneg_right h.freq.2 ht.le) (h.launchA_cos w hz')
      (abs_nonneg _) (by positivity)
    linarith only [hi,mul_le_mul_of_nonneg_left (h.reciprocal hz') (show 0 ≤ q^9*t^2 by positivity),
      mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^9*t^2 by positivity)]
  have he : |F ρ - (m-k*t*π₀)| ≤ q^4*t^2 := by
    rw [show F ρ = m-sin (k*t*π₀) by simp [F,Density.harmonic,w.initial.2,mul_assoc],
      sub_sub_sub_cancel_left,abs_sub_comm]
    have hx' : k*t*π₀ ≤ q*t*q := by gcongr; exact h.freq.2; exact h.phase.2
    exact (sin_error (by positivity)).trans
      ((pow_le_pow_left₀ (by positivity) hx' 2).trans_eq (by ring))
  change |F x - (m-k*t*π₀)| ≤ _
  rw [abs_sub_comm] at hu
  linarith only [abs_sub_le (F x) (F ρ) (m-k*t*π₀),hu,he,
    mul_le_mul_of_nonneg_left (show ρ-x ≤ q by linarith [hx.1,h.limit]) (show 0 ≤ q^10*t^2 by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 4 ≤ 11)) (sq_nonneg t)]

theorem drift_initial (θ : ℝ) :
    |rotate k θ u (w.A (r u)) (w.V (r u)) - (m-k*t*π₀)*cos θ| ≤ 23*q^11*t^2 := by
  let a := m-k*t*π₀
  let U := w.A (r u)-cos (k*u)
  let W := w.V (r u)-sin (k*u)-a
  have hv : |W| ≤ 10*q^11*t^2 := by
    unfold W
    rw [h.core.top,h.start]
    exact h.launch_drift w (left_mem_Icc.mpr h.wall_le)
  have hu : |U| ≤ 9*q^8*t^2 := by
    unfold U
    rw [h.core.top,h.start]
    exact h.launchA_cos w (left_mem_Icc.mpr h.wall_le)
  have hp := h.pos
  have hk := h.freq.1
  have ht := h.core.pos
  have hc : |cos (θ-k*u)-cos θ| ≤ 2*q^3*t := by
    refine (abs_cos_sub_cos_le _ _).trans ?_
    rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_pos (mul_pos hk h.core.start.1)]
    exact (mul_le_mul h.freq.2 h.start_le h.core.start.1.le hp.le).trans_eq (by ring)
  have he : rotate k θ u (w.A (r u)) (w.V (r u)) - (m-k*t*π₀)*cos θ =
      U*sin (θ-k*u)+W*cos (θ-k*u)+a*(cos (θ-k*u)-cos θ) := by
    unfold U W a rotate
    ring
  rw [he]
  refine (abs_add_le ..).trans ((add_le_add (abs_add_le ..) le_rfl).trans ?_)
  rw [abs_mul,abs_mul,abs_mul]
  have hh : |a| * |cos (θ-k*u)-cos θ| ≤ (2*q^3*t)*(2*q^3*t) :=
    mul_le_mul h.drift hc (abs_nonneg _) (by positivity)
  linarith only [hh,hu,hv,mul_le_of_le_one_right (abs_nonneg U) (abs_sin_le_one (θ-k*u)),
    mul_le_of_le_one_right (abs_nonneg W) (abs_cos_le_one (θ-k*u)),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 8 ≤ 11)) (sq_nonneg t),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 11)) (sq_nonneg t)]

theorem rotated_error {θ C : ℝ} (hs : s ∈ Icc u 1) (hC : 0 ≤ C)
    (hb : ∀ z ∈ Icc u s, |sin (θ-k*z)| ≤ C) :
    |rotate k θ s (w.A (r s)) (w.V (r s)) - (m-k*t*π₀)*cos θ| ≤
      23*q^11*t^2 + 105*q^5*t*C := by
  have hp := h.pos
  have hr := h.core.cont
  have hv := h.cv w
  have hf : ContinuousOn (fun z => k*(r z^4-1)*w.V (r z)*sin (θ-k*z)) (Ici u) := by fun_prop
  have hg : ContinuousOn (fun z => z*(r z-1)) (Ici u) := by fun_prop
  rw [h.harmonic_identity w θ hs,sub_right_comm]
  apply (abs_sub _ _).trans (add_le_add (h.drift_initial w θ) ?_)
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_integral_norm hs.1).trans
  have hi := (hg.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1 (μ := volume)
  apply (intervalIntegral.integral_mono_on hs.1
    ((hf.norm.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hs.1)
    (hi.const_mul (105*q^4*C)) ?_).trans
  · rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left ((mass_bound h.core hs).trans h.cost)
      (by positivity : 0 ≤ 105*q^4*C)).trans_eq (by ring)
  intro z hz
  rw [Real.norm_eq_abs,abs_mul]
  have hu := h.source w ⟨hz.1,hz.2.trans hs.2⟩
  exact (mul_le_mul hu (hb z hz) (abs_nonneg _) ((abs_nonneg _).trans hu)).trans_eq (by ring)

theorem shifted (hs : u ≤ s) :
    |w.V (r s)-sin (k*s) - (m-k*t*π₀)*cos (k*s)| ≤ 302*q^11*t*ramp s := by
  have hp := h.pos
  have ht := h.core.pos
  have hk := h.freq.1
  have hs₀ := h.core.start.1.trans_le hs
  unfold ramp
  rcases le_total 1 s with hw|hw
  · rw [min_eq_left hw,mul_one]
    apply (abs_sub ..).trans
    rw [abs_mul]
    linarith only [h.late_V w hw,h.drift,
      mul_le_of_le_one_right (abs_nonneg (m-k*t*π₀)) (abs_cos_le_one (k*s)),
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 3 ≤ 11)) ht.le]
  rw [min_eq_right hw]
  have hh := h.rotated_error w (θ := k*s) ⟨hs,hw⟩ (mul_pos hp hs₀).le (by
    intro z hz
    refine abs_sin_le_abs.trans ?_
    rw [abs_of_nonneg (sub_nonneg.mpr (mul_le_mul_of_nonneg_left hz.2 hk.le))]
    exact (sub_le_self _ (mul_pos hk (h.core.start.1.trans_le hz.1)).le).trans
      (mul_le_mul_of_nonneg_right h.freq.2 hs₀.le))
  rw [rotate_V] at hh
  linarith only [hh,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 11)) (mul_pos ht hs₀).le,
    mul_le_mul_of_nonneg_left (h.time.trans hs) (show 0 ≤ q^11*t by positivity),
    show 0 ≤ q^11*t*s by positivity]

end Setup

def regular (k a x V s : ℝ) :=
  4*x^3*(V-sin (k*s)-a*cos (k*s))*(V+sin (k*s))

def translated (k a x V s : ℝ) :=
  4*x^3*a*cos (k*s)*(V+sin (k*s))

theorem split_loss (k a x V s : ℝ) :
    4*x^3*V^2 - 4*x^3*sin (k*s)^2 =
      regular k a x V s + translated k a x V s := by
  unfold regular translated
  ring

namespace Setup
variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem cube (hs : u ≤ s) : 0 ≤ 4*r s^3 ∧ 4*r s^3 ≤ 5 := by
  have hr := h.core.region s hs
  have hp := zero_lt_one.trans hr.1
  exact ⟨by positivity,by linarith only [pow_le_pow_left₀ hp.le hr.2 3]⟩

theorem regular_bound (hs : u ≤ s) :
    |regular k (m-k*t*π₀) (r s) (w.V (r s)) s| ≤
      12080*q^14*t*Density.weight s := by
  have hp := h.pos
  have ht := h.core.pos
  have hz := (h.core.start.1.trans_le hs).le
  have hr := ramp_nonneg hz
  rw [regular,abs_mul,abs_mul,abs_of_nonneg (h.cube hs).1,← ramp_sq hz]
  exact (mul_le_mul (mul_le_mul (h.cube hs).2 (h.shifted w hs) (abs_nonneg _) (by norm_num))
    ((abs_add_le ..).trans (h.V_ramp w hs)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

theorem translated_bound (hs : u ≤ s) :
    |translated k (m-k*t*π₀) (r s) (w.V (r s)) s| ≤
      40*q^3*|m-k*t*π₀| * ramp s := by
  have hp := h.pos
  have ht := h.core.pos
  rw [translated,abs_mul,abs_mul,abs_mul,abs_of_nonneg (h.cube hs).1]
  have he := mul_le_of_le_one_right (mul_nonneg (h.cube hs).1 (abs_nonneg (m-k*t*π₀)))
    (abs_cos_le_one (k*s))
  exact (mul_le_mul (he.trans (mul_le_mul_of_nonneg_right (h.cube hs).2 (abs_nonneg _)))
    ((abs_add_le ..).trans (h.V_ramp w hs)) (abs_nonneg _) (by positivity)).trans_eq (by ring)

end Setup

private theorem sine_lower {k q s : ℝ} (hk : k ∈ Ioc 0 q) (hq : 1 ≤ q) (hs : 0 ≤ s) :
    -(4*q^2*Density.weight s) ≤ sin (2*(k*s)) := by
  have hp := hk.1
  rcases le_total 1 s with hw|hw
  · rw [Density.weight,min_eq_left (one_le_pow₀ hw)]
    linarith only [one_le_pow₀ hq (n := 2),neg_one_le_sin (2*(k*s))]
  have hh := Setup.sin_error (show 0 ≤ 2*(k*s) by positivity)
  rw [Density.weight,min_eq_right (pow_le_one₀ hs hw)]
  linarith only [(abs_le.mp hh).1,mul_nonneg hp.le hs,
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le hk.2 2) (sq_nonneg s)]

namespace Setup
variable (h : Setup e t u k ρ 0 m q δ r) (w : Row e t k ρ m)
include h

theorem translated_lower (hs : u ≤ s) (hm : -(q^3*t^2) ≤ m) :
    -(3100*q^14*t*Density.weight s) ≤ translated k m (r s) (w.V (r s)) s := by
  have hp := h.pos
  have ht := h.core.pos
  have hz := (h.core.start.1.trans_le hs).le
  have hr := ramp_nonneg hz
  have hh := h.shifted w hs
  have hb := h.drift
  simp only [mul_zero,sub_zero] at hh hb
  have h₀ : t ≤ ramp s := le_min h.cold (h.time.trans hs)
  have he : |m*cos (k*s)*(w.V (r s)-sin (k*s)-m*cos (k*s))| ≤ 604*q^14*t*Density.weight s := by
    rw [abs_mul,abs_mul,← ramp_sq hz]
    refine (mul_le_mul ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)).trans hb)
      hh (abs_nonneg _) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left h₀ (show 0 ≤ q^14*t*ramp s by positivity)]
  have hw := Density.weight_nonneg s
  have hi : -(8*q^14*t*Density.weight s) ≤ m*sin (2*(k*s)) := by
    rcases le_total 0 m with hm'|hm'
    · linarith only [mul_le_mul_of_nonneg_left (sine_lower h.freq h.one hz) hm',
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hb) (show 0 ≤ q^2*Density.weight s by positivity),
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 5 ≤ 14))
          (mul_nonneg ht.le hw)]
    have hu : sin (2*(k*s)) ≤ 2*q*ramp s := by
      unfold ramp
      rcases le_total 1 s with hv|hv
      · rw [min_eq_left hv]; linarith only [sin_le_one (2*(k*s)),h.one]
      rw [min_eq_right hv]
      have hk := h.freq.1
      refine (le_abs_self _).trans (abs_sin_le_abs.trans ?_)
      rw [abs_of_nonneg (by positivity : 0 ≤ 2*(k*s))]
      linarith only [mul_le_mul_of_nonneg_right h.freq.2 hz]
    rw [← ramp_sq hz]
    linarith only [mul_le_mul_of_nonpos_left hu hm',
      mul_le_mul_of_nonneg_right hm (show 0 ≤ q*ramp s by positivity),
      mul_le_mul_of_nonneg_left h₀ (show 0 ≤ q^4*t*ramp s by positivity),
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 4 ≤ 14))
        (show 0 ≤ t*ramp s^2 by positivity),
      show 0 ≤ q^14*t*ramp s^2 by positivity]
  rw [sin_two_mul] at hi
  have hg : -(620*q^14*t*Density.weight s) ≤ m*cos (k*s)*(w.V (r s)+sin (k*s)) := by
    linarith only [hi,(abs_le.mp he).1,sq_nonneg (m*cos (k*s)),show 0 ≤ q^14*t*Density.weight s by positivity]
  unfold translated
  linarith only [mul_le_mul_of_nonneg_left hg (h.cube hs).1,
    mul_le_mul_of_nonneg_right (h.cube hs).2 (show 0 ≤ q^14*t*Density.weight s by positivity)]

end Setup

end HawkingRadiation.Inner
