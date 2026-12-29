import HawkingRadiation.HarmonicShell

/-! # The static horizon term in harmonic coordinates -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.InnerEnd

open HawkingRadiation.Finite

def rest (y : ℝ) :=
  Inner.density0 AStar bStar 1 y - Inner.drift AStar bStar 1 / y

def base := staticPart (Inner.density0 AStar bStar 1) (1/AStar) (4/AStar)
    (Inner.drift AStar bStar 1)

def primitive (y : ℝ) := (y+bStar)^2*(Inner.radial0 AStar y)^4+
    4/AStar*y+Inner.drift AStar bStar 1*log y

variable {x y : ℝ}

theorem rest_cont (hy : 0 < y) : ContinuousAt rest y := by
  have ha := AStar_pos
  unfold rest Inner.density0 Inner.radial0
  fun_prop (disch := positivity)

private def poly (u : ℝ) :=
  let a := 1/AStar
  let b := bStar
  4*a*((3*a^2+6*a*b+b^2) + (a^3+6*a^2*b+3*a*b^2)*u +
    (2*a^3*b+3*a^2*b^2)*u^2 + a^3*b^2*u^3)

set_option maxHeartbeats 800000 in
theorem integrable : IntegrableOn rest (Ioi (1/AStar)) := by
  have ha := AStar_pos
  have hp := one_div_pos.mpr ha
  have hc : Continuous poly := by unfold poly; fun_prop
  refine integrable_squared (b:=poly 0) hp
    (fun x hx => (rest_cont (hp.trans_le hx)).continuousWithinAt)
    ((hc.continuousAt.tendsto.comp tendsto_inv_atTop_zero).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  simp only [Function.comp_apply,poly,rest,Inner.density0,Inner.radial0,
    Inner.drift,bMinus,cMinus]
  field_simp
  ring

theorem deriv (hy : 1/AStar ≤ y) :
    HasDerivAt primitive (kernel (y+bStar) - rest y) y := by
  have ha := AStar_pos
  have hp := (one_div_pos.mpr ha).trans_le hy
  have hr : HasDerivAt (Inner.radial0 AStar) (-(1/AStar)/y^2) y := by
    refine (((hasDerivAt_const y (1/AStar)).fun_div (hasDerivAt_id' y)
      hp.ne').const_add 1).congr_deriv ?_
    ring
  refine (((((hasDerivAt_id' y).add_const bStar).fun_pow 2).fun_mul
    (hr.fun_pow 4)).fun_add ((hasDerivAt_id' y).const_mul (4/AStar))).fun_add
    ((hasDerivAt_log hp.ne').const_mul (Inner.drift AStar bStar 1)) |>.congr_deriv ?_
  have he : radius (y+bStar) = Inner.radial0 AStar y := by
    rw [radius_inner (by linarith : 1/AStar ≤ y+bStar-bStar),add_sub_cancel_right]
  simp only [kernel,he,rest,Inner.density0]
  field_simp
  ring

theorem shift : 1/AStar + bStar = lead limitSpeed 2 := by
  rw [shift_eq]; ring

theorem shell_eq (hy : 1/AStar ≤ y) :
    shell (lead limitSpeed 2) (y+bStar) = primitive y - primitive (1/AStar) +
      (∫ x in (1/AStar)..y, rest x) := by
  have ha := AStar_pos
  have hp := one_div_pos.mpr ha
  have hk : ContinuousOn (fun x => kernel (x+bStar)) (Icc (1/AStar) y) := by
    intro x hx
    have hu := (lead_positive (r:=2) le_rfl)
    rw [← shift] at hu
    exact ((kernel_cont (hu.trans_le (add_le_add_left hx.1 bStar))).comp (f:=fun u => u+bStar)
      (by fun_prop)).continuousWithinAt
  have hr : ContinuousOn rest (Icc (1/AStar) y) :=
    fun x hx => (rest_cont (hp.trans_le hx.1)).continuousWithinAt
  have hi := hk.intervalIntegrable_of_Icc (μ:=volume) hy
  have hj := hr.intervalIntegrable_of_Icc (μ:=volume) hy
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f':=fun x => kernel (x+bStar)-rest x)
    (fun x hx => deriv ((uIcc_of_le hy ▸ hx : x ∈ Icc _ _).1)) (hi.sub hj)
  rw [intervalIntegral.integral_sub hi hj,intervalIntegral.integral_comp_add_right,
    shift] at hd
  exact sub_eq_iff_eq_add.mp hd

theorem radius_power :
    Tendsto (fun s => s*(s*((radius s)^4-1)-4/AStar)) atTop
      (𝓝 (bMinus AStar bStar)) := by
  have hh := Series.previous Series.inner.fourth
  rw [show 4*(1/AStar)=4/AStar by ring,
    show 6*(1/AStar)^2+4*(bStar/AStar) = bMinus AStar bStar by
      unfold bMinus cMinus; ring] at hh
  exact hh

theorem log_shift : Tendsto (fun s => log (s-bStar)-log s) atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x:=bStar)).div_atTop (tendsto_id (α:=ℝ))).const_sub 1
  rw [sub_zero] at ht
  have hh := ht.log one_ne_zero
  rw [log_one] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,eventually_gt_atTop bStar] with x hx hx'
  simp only [id_eq]
  rw [← log_div (sub_pos.mpr hx').ne' hx.ne',sub_div,div_self hx.ne']

theorem lower : primitive (1/AStar) = (lead limitSpeed 2)^2*2^4+
    4/AStar*(1/AStar) + Inner.drift AStar bStar 1*log (1/AStar) := by
  have ha := AStar_pos
  rw [primitive,shift,Inner.radial0,div_self (one_div_pos.mpr ha).ne']
  norm_num

theorem limit :
    Tendsto (fun s => shell (lead limitSpeed 2) s -
      principal (cMinus AStar) (bMinus AStar bStar) s) atTop
      (𝓝 (base + 6/AStar^2 - 2^4*(lead limitSpeed 2)^2)) := by
  have ht : Tendsto (fun s => s-bStar) atTop atTop := by
    simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id
  have hh := intervalIntegral_tendsto_integral_Ioi _ integrable ht
  have hw := ((((radius_power.add (log_shift.const_mul (Inner.drift AStar bStar 1))).add hh
    ).sub_const (4/AStar*bStar)).sub_const (primitive (1/AStar)))
  have he : bMinus AStar bStar + Inner.drift AStar bStar 1*0 +
      (∫ x in Ioi (1/AStar), rest x) - 4/AStar*bStar - primitive (1/AStar) =
      base + 6/AStar^2 - 2^4*(lead limitSpeed 2)^2 := by
    rw [lower]
    unfold base staticPart rest bMinus cMinus
    ring
  rw [he] at hw
  refine hw.congr' ?_
  filter_upwards [ht.eventually (eventually_ge_atTop (1/AStar))] with x hx
  have hu := shell_eq (y:=x-bStar) hx
  rw [sub_add_cancel] at hu
  rw [hu,radius_inner (s:=x) hx]
  simp only [primitive,sub_add_cancel,principal,cMinus,Inner.drift]
  ring

end HawkingRadiation.ReferenceWave.InnerEnd
