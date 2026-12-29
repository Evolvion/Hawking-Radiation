import HawkingRadiation.ChargedStaticFields

/-! # Extracting the constant at the charged outer endpoint -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged.Static
open ReferenceWave

def a (r : ℝ) := field r+r^2/6+5*r/3+6*log r
def b (r : ℝ) := (flux r+r^3/3+r^2)/r
def factor (r : ℝ) := -2+12/r-24/r^2+20/r^3-6/r^4
def primitive (r : ℝ) :=
  factor r*field r-2*(r-1)^2*flux r/r^3-r^2-2*r-12*log r

theorem shift_large : Tendsto (fun r : ℝ => r-1) atTop atTop := by
  simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id

theorem log_small : Tendsto (fun r : ℝ => log r/r) atTop (𝓝 0) := by
  simpa only [Real.rpow_one] using
    (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero

theorem shift_log : Tendsto (fun r : ℝ => log (r-1)-log r) atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_id (α:=ℝ))).const_sub 1
  rw [sub_zero] at hh
  have hl := hh.log one_ne_zero
  rw [log_one] at hl
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp := zero_lt_one.trans hx
  simp only [id_eq]
  rw [← log_div (sub_pos.mpr hx).ne' hp.ne',sub_div,div_self hp.ne']

theorem a_limit : Tendsto a atTop (𝓝 (D+11/6)) := by
  have hu : Tendsto (fun x : ℝ => 1/(x-1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop shift_large
  have ht := log_small.comp shift_large
  have hh := (((((shift_log.const_mul (-6)).add ((ht.add hu).const_mul 4)).sub
    ((hu.pow 2).div_const 2)).sub (hu.const_mul C)).add_const (D+11/6))
  norm_num at hh
  refine hh.congr' (.of_forall fun x => ?_)
  simp only [a,field,div_eq_mul_inv,mul_inv_rev]
  ring

theorem b_limit : Tendsto b atTop (𝓝 (-3)) := by
  have hu : Tendsto (fun x : ℝ => 1/(x-1)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop shift_large
  have ht := shift_log.div_atTop (tendsto_id (α:=ℝ))
  have hh := ((((hu.add_const (C+13/3)).div_atTop (tendsto_id (α:=ℝ))).sub
    ((ht.add log_small).const_mul 4)).sub_const 3)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hp := zero_lt_one.trans hx
  have hs := sub_pos.mpr hx
  simp only [b,flux]
  field_simp
  ring

theorem primitive_limit : Tendsto primitive atTop (𝓝 (-2*D-17)) := by
  let F (u v w z : ℝ) := -2*v+4-10/3*u+u^2+
    (12-24*u+20*u^2-6*u^3)*(-5/3-6*w+u*v)+2*(-5/3+u-(1-u)^2*z)
  have hc : Continuous (fun p : ℝ × ℝ × ℝ × ℝ => F p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold F; fun_prop
  have hh := hc.continuousAt.tendsto.comp
    (tendsto_inv_atTop_zero.prodMk_nhds (a_limit.prodMk_nhds (log_small.prodMk_nhds b_limit)))
  change Tendsto _ _ (𝓝 (F 0 (D+11/6) 0 (-3))) at hh
  rw [show F 0 (D+11/6) 0 (-3) = -2*D-17 by unfold F; ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp_apply,F,a,b,primitive,factor]
  field_simp
  ring

end HawkingRadiation.Charged.Static
