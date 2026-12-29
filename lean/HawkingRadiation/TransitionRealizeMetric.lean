import HawkingRadiation.TransitionRealizeCharge

/-! # The prescribed lower envelope is valid

The rate of N differs from its charged value by at most 4 L ε.
In particular the horizon remains the only zero in the physical
domain and the error in f is at most 24 L ε.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response.Realize.Direction
open Freedom.Inner (quad)

def referenceRate (τ x : ℝ) := 1-(1-τ)/x^2

private theorem rn_integral (τ : ℝ) {r : ℝ} (hr : 1 ≤ r) :
    quad (referenceRate τ) r = r*Layer.RN τ r := by
  let R (x : ℝ) := x-(2-τ)+(1-τ)/x
  have hp (x : ℝ) (hx : x ∈ Icc (1:ℝ) r) := (zero_lt_one.trans_le hx.1).ne'
  have hc : ContinuousOn R (Icc 1 r) := by unfold R; fun_prop (disch := exact hp)
  have hd : ContinuousOn (referenceRate τ) (Icc 1 r) := by
    unfold referenceRate
    fun_prop (disch := exact fun x hx => (pow_pos (zero_lt_one.trans_le hx.1) 2).ne')
  have he (x : ℝ) (hx : x ∈ Ioo (1:ℝ) r) :
      HasDerivAt R (referenceRate τ x) x := by
    refine (((hasDerivAt_id' x).sub_const (2-τ)).fun_add
      ((hasDerivAt_const x (1-τ)).fun_div (hasDerivAt_id' x)
      (zero_lt_one.trans hx.1).ne')).congr_deriv ?_
    unfold referenceRate
    ring
  rw [quad,intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr hc he
    (hd.intervalIntegrable_of_Icc hr)]
  have hu := zero_lt_one.trans_le hr
  unfold R Layer.RN
  field_simp
  ring

namespace Small

variable {p : Direction} {ε r : ℝ} (h : p.Small ε)
include h

theorem square_loss (r : ℝ) : 0 ≤ 1 - (p.A ε r)^2 ∧ 1 - (p.A ε r)^2 ≤ 2*p.L*ε := by
  have hh := h.A_bounds r
  exact ⟨by nlinarith [hh.1,hh.2],by nlinarith [(h.A_loss r).2,sq_nonneg (1-p.A ε r)]⟩

theorem product_error (hr : 1 ≤ r) :
    |p.A ε r*p.Z ε r - (1-p.τ)| ≤ 2*p.L*ε := by
  rw [show p.A ε r*p.Z ε r - (1-p.τ) =
    p.A ε r*(p.Z ε r-(1-p.τ)) + -((1-p.A ε r)*(1-p.τ)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_of_pos (h.A_pos r),abs_neg,abs_mul,abs_of_nonneg (h.A_loss r).1,
    abs_of_pos (sub_pos.mpr p.temp.2)]
  have h₁ := (mul_le_of_le_one_left (abs_nonneg _) (h.A_bounds r).2).trans (h.charge_error hr)
  have h₂ := (mul_le_of_le_one_right (h.A_loss r).1
    (sub_le_self 1 p.temp.1.le)).trans (h.A_loss r).2
  exact (add_le_add h₁ h₂).trans_eq (by ring)

theorem rate_error (hr : 1 ≤ r) : |p.rate ε r - referenceRate p.τ r| ≤ 4*p.L*ε := by
  rw [rate,referenceRate,
    show (p.A ε r)^2 - p.A ε r*p.Z ε r/r^2 - (1-(1-p.τ)/r^2) =
      -(1-(p.A ε r)^2) + -((p.A ε r*p.Z ε r-(1-p.τ))/r^2) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_of_nonneg (h.square_loss r).1,abs_neg,abs_div,abs_of_nonneg (sq_nonneg r)]
  have hh := (div_le_self (abs_nonneg _) (one_le_pow₀ hr (n := 2))).trans (h.product_error hr)
  exact (add_le_add (h.square_loss r).2 hh).trans_eq (by ring)

theorem rate_pos (hr : 1 ≤ r) : 0 < p.rate ε r := by
  have h₁ : p.τ ≤ referenceRate p.τ r := by
    unfold referenceRate
    linarith only [div_le_self (sub_nonneg.mpr p.temp.2.le) (one_le_pow₀ hr (n := 2))]
  have h₂ := h.thermal
  unfold K at h₂
  linarith only [h₁,h₂,(abs_le.mp (h.rate_error hr)).1,p.temp.1]

theorem N_pos (hr : 1 < r) : 0 < p.N ε r := by
  apply intervalIntegral.integral_pos hr
  · exact (p.smooth_rate ε).continuousOn.mono (fun _ hx => zero_lt_one.trans_le hx.1)
  · exact fun _ hx => (h.rate_pos hx.1.le).le
  exact ⟨r,right_mem_Icc.mpr hr.le,h.rate_pos hr.le⟩

theorem metric_pos (hr : 1 < r) : 0 < p.metric ε r :=
  div_pos (h.N_pos hr) (mul_pos (zero_lt_one.trans hr) (sq_pos_of_pos (h.A_pos r)))

theorem metric_nonneg (hr : 1 ≤ r) : 0 ≤ p.metric ε r := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [metric_left]
  exact (h.metric_pos hr).le

theorem N_error (hr : 1 ≤ r) : |p.N ε r - r*Layer.RN p.τ r| ≤ 4*p.L*ε*r := by
  have hp (x : ℝ) (hx : x ∈ Icc (1:ℝ) r) := (pow_pos (zero_lt_one.trans_le hx.1) 2).ne'
  have hc : ContinuousOn (referenceRate p.τ) (Icc 1 r) := by
    unfold referenceRate
    fun_prop (disch := exact hp)
  have hd := (p.smooth_rate ε).continuousOn.mono
    (show Icc (1:ℝ) r ⊆ Ioi 0 from fun _ hx => zero_lt_one.trans_le hx.1)
  have hh (s : ℝ) (hs : s ∈ uIoc (1:ℝ) r) :
      ‖p.rate ε s - referenceRate p.τ s‖ ≤ 4*p.L*ε := by
    rw [uIoc_of_le hr] at hs
    rw [Real.norm_eq_abs]
    exact h.rate_error hs.1.le
  rw [← rn_integral _ hr,N,quad,quad,← intervalIntegral.integral_sub
    (hd.intervalIntegrable_of_Icc hr) (hc.intervalIntegrable_of_Icc hr),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hh).trans ?_
  have hL := p.L_pos
  have he := h.positive
  rw [abs_of_nonneg (sub_nonneg.mpr hr)]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (by positivity)

theorem metric_error (hr : 1 < r) :
    |p.metric ε r - Layer.RN p.τ r| ≤ p.K*ε := by
  have hp := zero_lt_one.trans hr
  have hL := p.L_pos
  have he := h.positive
  have ha := h.A_pos r
  have hf := rn_speed_bounds (show p.τ ∈ Ioc (0:ℝ) 1 from ⟨p.temp.1,p.temp.2.le⟩) hr
  have hn := h.N_error hr.le
  have hm := h.square_loss r
  have hd : (1:ℝ)/4 ≤ (p.A ε r)^2 := by nlinarith [(h.A_bounds r).1]
  rw [metric,div_sub' (by positivity : r * (p.A ε r)^2 ≠ 0),
    abs_div,abs_of_pos (by positivity : 0 < r * (p.A ε r)^2),div_le_iff₀ (by positivity)]
  have hu : r*Layer.RN p.τ r*(1-(p.A ε r)^2) ≤ r*(2*p.L*ε) :=
    mul_le_mul (mul_le_of_le_one_right hp.le hf.2.1) hm.2 hm.1 hp.le
  have hv := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ p.K*ε*r from mul_nonneg (mul_nonneg p.K_pos.le he.le) hp.le)
  unfold K at hv ⊢
  rw [abs_le]
  have hw := mul_nonneg (mul_pos hp hf.1).le hm.1
  constructor <;> linarith only [hv,hu,hw,(abs_le.mp hn).1,(abs_le.mp hn).2,
    mul_pos (mul_pos hL he) hp]

theorem margin (hr : 1 < r) : p.metric ε r - p.lower ε r ∈ Icc 0 (2*p.K*ε) := by
  have hh := abs_le.mp (h.metric_error hr)
  unfold lower
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

end Small
end HawkingRadiation.Response.Realize.Direction
