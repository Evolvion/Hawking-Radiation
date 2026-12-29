import HawkingRadiation.HarmonicMoment
import HawkingRadiation.ChargedStaticLimit

/-! # Outer static moment of the charged benchmark -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged.Static
open ReferenceWave

def rem (x : ℝ) := density0 1 x-12/x

theorem rem_cont : ContinuousOn rem (Ici 12) := by
  let f (x : ℝ) := (6-24/x+30/x^2-12/x^3)*(-(field x)*2)/x^2-2*1^2-12/x
  have hc : ContinuousOn f (Ici 12) := by
    intro x hx
    have hu : 1 < x := lt_of_lt_of_le (by norm_num) hx
    have hp := zero_lt_one.trans hu
    have hf := (field_deriv hu).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold f
    fun_prop (disch := positivity)
  refine hc.congr (fun x hx => ?_)
  simp only [rem,density0,field_eq (show 12 ≤ x from hx),f]

theorem rem_log :
    Tendsto (fun r : ℝ => r^2*rem r-72*log r) atTop (𝓝 (-12*(D+11/6)-70)) := by
  let F (u v w : ℝ) := -12*v+10-4*u+(48-60*u+24*u^2)*(-5/3-6*w+u*v)
  have hc : Continuous (fun p : ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2) := by unfold F; fun_prop
  have hh := hc.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.prodMk_nhds (a_limit.prodMk_nhds log_small))
  change Tendsto _ _ (𝓝 (F 0 (D+11/6) 0)) at hh
  rw [show F 0 (D+11/6) 0 = -12*(D+11/6)-70 by unfold F; ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_ge_atTop 12] with x hx
  have hp : 0 < x := by linarith
  simp only [Function.comp_apply,F,a,rem,density0,field_eq hx]
  field_simp
  ring

theorem integrable_rem : IntegrableOn rem (Ioi 12) := by
  have hl := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
  simp only [← Real.sqrt_eq_rpow] at hl
  have hh := (rem_log.div_atTop tendsto_sqrt_atTop).add (hl.const_mul 72)
  rw [mul_zero,add_zero] at hh
  refine integrable_decay (C:=1) (by norm_num) (by norm_num : (1/2-2:ℝ) < -1) rem_cont ?_
  filter_upwards [hh.abs.eventually_lt_const (show |(0:ℝ)| < 1 by norm_num),
    eventually_ge_atTop 12] with x hx h'
  have hp : 0 < x := by linarith
  rw [show (x^2*rem x-72*log x)/√x+72*(log x/√x) = x^2*rem x/√x by ring,
    abs_div,abs_of_pos (sqrt_pos.mpr hp),abs_mul,abs_of_pos (sq_pos_of_pos hp),
    div_lt_iff₀ (sqrt_pos.mpr hp),one_mul] at hx
  rw [one_mul,rpow_sub hp,rpow_two,← sqrt_eq_rpow,le_div_iff₀ (sq_pos_of_pos hp),mul_comm]
  exact hx.le

variable {x : ℝ}

theorem factor_deriv (hx : 1 < x) :
    HasDerivAt factor (-12/x^2+48/x^3-60/x^4+24/x^5) x := by
  have hp := zero_lt_one.trans hx
  have hd := hasDerivAt_id' x
  have h₁ := ((hasDerivAt_const _ (12:ℝ)).fun_div hd hp.ne').const_add (-2)
  have h₂ := h₁.fun_sub ((hasDerivAt_const _ (24:ℝ)).fun_div (hd.fun_pow 2) (by positivity))
  have h₃ := h₂.fun_add ((hasDerivAt_const _ (20:ℝ)).fun_div (hd.fun_pow 3) (by positivity))
  refine (h₃.fun_sub ((hasDerivAt_const _ (6:ℝ)).fun_div (hd.fun_pow 4)
    (by positivity))).congr_deriv ?_
  field_simp
  ring

set_option maxHeartbeats 600000 in
theorem primitive_deriv (hx : 12 ≤ x) : HasDerivAt primitive (rem x) x := by
  have hr : 1 < x := by linarith
  have hp := zero_lt_one.trans hr
  have ht := sub_pos.mpr hr
  have hd := hasDerivAt_id' x
  have hg := ((((hd.sub_const 1).fun_pow 2).const_mul 2).fun_mul
    (flux_deriv hr)).fun_div (hd.fun_pow 3) (by positivity)
  have hf := ((factor_deriv hr).fun_mul (field_deriv hr)).fun_sub hg
  refine (((hf.fun_sub (hd.fun_pow 2)).fun_sub (hd.const_mul 2)).fun_sub
    ((hasDerivAt_log hp.ne').const_mul 12)).congr_deriv ?_
  rw [rem,density0,field_eq hx,speed_eq hr]
  unfold factor
  field_simp
  ring

theorem outer : staticPart (density0 1) 12 2 12 - 12^2 = -2*D-17 := by
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun _ hx => primitive_deriv hx) integrable_rem primitive_limit
  unfold rem at hh
  rw [staticPart,hh,primitive,field_zero,flux_zero]
  ring

end HawkingRadiation.Charged.Static
