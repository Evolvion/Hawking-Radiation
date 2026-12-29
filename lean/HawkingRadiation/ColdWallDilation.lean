import HawkingRadiation.ColdWallData

/-! # A two-radius estimate for the pressure and the speed -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

def Δ (e : Exterior) (r : ℝ) := e.A r-e.g r
def J (e : Exterior) (r : ℝ) := e.A r*(1-e.f r+2*e.P r)
def lapseRate (e : Exterior) (r : ℝ) := e.A r*e.U r
def speedRate (e : Exterior) (r : ℝ) := J e r-e.f r*lapseRate e r

variable (e : Exterior) {r x b : ℝ}

theorem lapseRate_nonneg (hr : 1 < r) : 0 ≤ lapseRate e r :=
  mul_nonneg (e.A_pos hr.le).le (e.U_nonneg hr)

theorem speed_eq (hr : 1 < r) :
    speedRate e r = e.A r*(1-e.f r-e.E r+e.P r) := by
  unfold speedRate J lapseRate
  rw [mul_left_comm (e.f r),e.fU hr]
  ring

theorem speed_deriv (hr : 1 < r) : HasDerivAt e.g (speedRate e r/r) r := by
  rw [speed_eq e hr]
  exact e.dg hr

theorem speed_upper (hr : 1 < r) : speedRate e r ≤ Δ e r := by
  rw [speed_eq e hr,Δ,Exterior.g,← mul_one_sub]
  exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (e.radial hr.le)).2]) (e.A_pos hr.le).le

theorem delta_deriv (hr : 1 < r) :
    HasDerivAt (Δ e) (((1+e.f r)*lapseRate e r-J e r)/r) r := by
  refine ((e.dA hr).fun_sub (speed_deriv e hr)).congr_deriv ?_
  unfold speedRate lapseRate Exterior.U
  ring

theorem j_deriv (hr : 1 < r) :
    HasDerivAt (J e)
      ((6*e.f r*lapseRate e r+2*Δ e r-3*J e r-2*e.A r*e.V r)/r) r := by
  have hp := e.f_pos hr
  have h₀ := zero_lt_one.trans hr
  refine ((e.dA hr).fun_mul (((e.df hr).const_sub 1).fun_add
    ((e.dP hr).const_mul 2))).congr_deriv ?_
  unfold Δ J lapseRate Exterior.g Exterior.U Exterior.V
  field_simp
  ring

theorem j_lower (hr : 1 < r) : -2*Δ e r ≤ J e r := by
  have hp := zero_lt_one.trans hr
  have hh := e.dip_pos hr.le
  rw [Exterior.dip,mul_assoc] at hh
  have ht := pos_of_mul_pos_right hh hp.le
  unfold J Δ Exterior.g
  linarith

def paired (e : Exterior) (b x : ℝ) :=
  x/b*(2-x/b)*Δ e x+x/b*(x/b-1)*J e x

theorem paired_deriv (hx : 1 < x) (hb : 0 < b) :
    HasDerivAt (paired e b)
    ((x/b*((2-x/b)*(1-e.f x)+(4*(x/b)-2)*e.f x)*lapseRate e x+
      2*(x/b)*(1-x/b)*e.A x*e.V x)/x) x := by
  have hp := zero_lt_one.trans hx
  have hw := (hasDerivAt_id' x).div_const b
  refine ((((hw.fun_mul (hw.const_sub 2)).fun_mul (delta_deriv e hx))).fun_add
    ((hw.fun_mul (hw.sub_const 1)).fun_mul (j_deriv e hx))).congr_deriv ?_
  field_simp
  ring

theorem dilation (hr : 1 < r) :
    4*Δ e r-J e r ≤ 4.5*Δ e (1.5*r) := by
  let b := 1.5*r
  have hp := zero_lt_one.trans hr
  have hb : 0 < b := by unfold b; positivity
  have hu : r ≤ b := by unfold b; linarith
  have hm : MonotoneOn (paired e b) (Icc r b) := by
    refine mono_of_deriv (convex_Icc _ _) ?_
    intro x hx
    have h₀ := hr.trans_le hx.1
    have hx₀ := zero_lt_one.trans h₀
    have hw : x/b ≤ 1 := (div_le_one hb).mpr hx.2
    have h₁ : 2-x/b ≥ 0 := by linarith
    have h₂ : 4*(x/b)-2 ≥ 0 := by
      have hh := (le_div_iff₀ hb).mpr (show (2/3)*b ≤ x by unfold b; linarith [hx.1])
      linarith
    have h₃ := sub_nonneg.mpr hw
    have h₄ := e.f_pos h₀
    have h₅ := sub_nonneg.mpr (e.f_lt_one h₀.le).le
    have h₆ := e.A_pos h₀.le
    have h₇ := e.V_nonneg h₀.le
    have h₈ := lapseRate_nonneg e h₀
    exact ⟨_,paired_deriv e h₀ hb,by positivity⟩
  have hh := hm (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  rw [paired,paired,div_self hb.ne',show r/b = 2/3 by unfold b; field_simp; ring] at hh
  change _ ≤ 4.5*Δ e b
  linarith

theorem j_dilation (hr : 1 < r) : -J e r ≤ 1.5*(1-e.g (1.5*r)) := by
  have hd := dilation e hr
  have hu : 1 ≤ 1.5*r := by linarith
  unfold Δ at hd
  have hl := j_lower e hr
  unfold Δ at hl
  linarith [e.lapse_le_one hu]

end HawkingRadiation.Uniform.ColdWall
