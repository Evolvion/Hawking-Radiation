import HawkingRadiation.TransitionRealizeMetric

/-! # Energy inequalities and the three radial equations -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response.Realize.Direction.Small

variable {p : Direction} {ε r : ℝ} (h : p.Small ε)
include h

theorem excess (hr : 1 < r) :
    p.effective ε r - p.d r ∈ Icc 0 (5*p.K*ε*p.c r) := by
  obtain ⟨hl,hu⟩ := h.margin hr
  have hc := (p.pos r).1
  rw [effective,add_sub_cancel_left]
  refine ⟨mul_nonneg (mul_nonneg (by norm_num) hl) hc,?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hu]) hc

theorem effective_bounds (hr : r ∈ Icc p.a p.b) :
    p.effective ε r ∈ Icc 0 (6*p.M) := by
  obtain ⟨hc,hd⟩ := p.pos r
  have hu := p.cap r hr
  have hx := h.excess (p.start.trans_le hr.1)
  have he := mul_le_mul_of_nonneg_right (h.thermal.trans p.temp.2).le hc
  exact ⟨by linarith [hx.1],by linarith [hx.2]⟩

theorem V_bounds (hr : 1 ≤ r) : p.V ε r ∈ Icc 0 (2*p.Q ε r) := by
  have hp := zero_lt_one.trans_le hr
  have he := h.positive
  have hz := h.Z_pos hr
  have ha := h.A_pos r
  by_cases hh : r ∈ Icc p.a p.b
  · have heff := h.effective_bounds hh
    have hb := p.b_pos
    have hu := mul_le_mul_of_nonneg_right
      (mul_le_mul (pow_le_pow_left₀ hp.le hh.2 3) heff.2 heff.1 (by positivity)) he.le
    have hw : r^3*(ε*p.effective ε r) ≤ 2*p.Z ε r := by
      linarith only [hu,h.stress,h.charge_lower hr]
    rw [V,Q]
    refine ⟨div_nonneg (mul_nonneg hp.le (mul_nonneg he.le heff.1)) ha.le,?_⟩
    field_simp
    linarith only [hw]
  · obtain ⟨hc,hd⟩ := p.support r hh
    rw [V,effective,hc,hd,Q]
    simp only [mul_zero,add_zero,zero_div,mem_Icc]
    exact ⟨le_rfl,by positivity⟩

theorem dec (hr : 1 ≤ r) : |p.P ε r| ≤ p.E ε r ∧ |p.S ε r| ≤ p.E ε r := by
  have hp := zero_lt_one.trans_le hr
  have he := h.positive
  have ha := h.A_pos r
  have hc := (p.pos r).1
  have hu : 0 ≤ p.U ε r := by unfold U; positivity
  have hm := mul_nonneg (h.metric_nonneg hr) hu
  obtain ⟨hv,hw⟩ := h.V_bounds hr
  rw [P,S,E,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hv,hw,hm]

theorem temperature : p.A ε 1 * (1+2*p.P ε 1) = p.τ := by
  have ha := h.A_pos 1
  rw [P,Q,Z_left]
  field_simp
  ring

theorem nondegenerate : 0 < 1 + 2*p.P ε 1 :=
  pos_of_mul_pos_right (h.temperature.symm ▸ p.temp.1) (h.A_pos 1).le

theorem control (hr : 1 < r) :
    (p.E ε r + p.P ε r)/p.metric ε r = p.U ε r := by
  rw [div_eq_iff (h.metric_pos hr).ne',E,P]
  ring

theorem metric_deriv (hr : 1 < r) :
    HasDerivAt (p.metric ε) ((1-p.metric ε r-2*p.E ε r)/r) r := by
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  refine ((p.dN ε hp).fun_div ((hasDerivAt_id' r).fun_mul ((p.dA ε hp).fun_pow 2))
    (by positivity : r * (p.A ε r)^2 ≠ 0)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,E,metric,Q,U,rate]
  field_simp
  ring

theorem lapse_deriv (hr : 1 < r) :
    HasDerivAt (p.A ε) (p.A ε r*((p.E ε r+p.P ε r)/p.metric ε r)/r) r := by
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  refine (p.dA ε hp).congr_deriv ?_
  rw [h.control hr,U]
  field_simp

theorem pressure_deriv (hr : 1 < r) :
    HasDerivAt (p.P ε)
      ((2*p.S ε r-((p.E ε r+p.P ε r)/p.metric ε r)*(1-p.metric ε r+2*p.P ε r)/2)/r) r := by
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  refine (((p.dZ ε hp).fun_div (((hasDerivAt_id' r).fun_pow 2).fun_mul (p.dA ε hp))
    (by positivity : r^2*p.A ε r ≠ 0)).neg.div_const 2).congr_deriv ?_
  rw [h.control hr]
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,S,E,P,Q,U,V,effective,source]
  field_simp
  ring

end HawkingRadiation.Response.Realize.Direction.Small
