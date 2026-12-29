import HawkingRadiation.HarmonicOuterStatic

/-! # Boundary constants from changing the large-radius cutoff -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.OuterEnd

open HawkingRadiation.Finite

def U (s : ℝ) := outerRadius s - s
def V (s : ℝ) := s*(U s-muStar/2)
def ratio (s : ℝ) := outerRadius s/s

theorem ratio_limit : Tendsto ratio atTop (𝓝 1) := Series.outer.limit

theorem u_limit : Tendsto U atTop (𝓝 (muStar/2)) := by
  refine Series.outer.first.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold Series.nextTerm U
  field_simp

theorem v_limit : Tendsto V atTop (𝓝 (muStar^2/12)) := by
  refine Series.outer.second.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Series.nextTerm,V,U]
  field_simp

def fieldTerm (r : ℝ) := (-6*muStar/r+4*muStar^2/r^2)*field r - muStar*r
def fluxTerm (s : ℝ) := (2*speed (outerRadius s)/outerRadius s-2/s)*flux (outerRadius s)
    - muStar*outerRadius s
def radialTerm (s : ℝ) := (outerRadius s)^2 + 3*muStar*outerRadius s - s^2 - 4*muStar*s

theorem fieldTerm_limit : Tendsto fieldTerm atTop (𝓝 (13/3*muStar^2)) := by
  have hh : Tendsto (fun r : ℝ => 4*muStar^2/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hw := ((hh.const_add (-6*muStar)).mul
    (error_field_limit.sub_const (5*muStar/6))).sub_const (2*muStar^2/3)
  rw [show (-6*muStar+0)*(0-5*muStar/6)-2*muStar^2/3 = 13/3*muStar^2 by ring] at hw
  refine hw.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  unfold fieldError fieldTerm
  field_simp
  ring

theorem fluxTerm_limit : Tendsto fluxTerm atTop (𝓝 (31/18*muStar^2)) := by
  have hf := error_flux_limit.comp outerRadius_large
  have hh := ((((u_limit.mul ratio_limit).const_add muStar).const_mul 2).mul
    (hf.const_sub (muStar/2))).add
      ((ratio_limit.mul (v_limit.add (u_limit.pow 2))).const_mul (2/3))
  rw [show 2*(muStar+(muStar/2)*1)*(muStar/2-0)+2/3*(1*(muStar^2/12+(muStar/2)^2)) =
    31/18*muStar^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,outerRadius_large.eventually (eventually_gt_atTop 0)]
    with s hs hr
  simp only [Function.comp_apply,V,U,ratio,fluxTerm,fluxError,speed,Transfer.schwarzschild]
  field_simp
  ring

theorem radialTerm_limit : Tendsto radialTerm atTop (𝓝 (23/12*muStar^2)) := by
  have hh := ((v_limit.const_mul 2).add (u_limit.pow 2)).add (u_limit.const_mul (3*muStar))
  rw [show 2*(muStar^2/12)+(muStar/2)^2+3*muStar*(muStar/2)=23/12*muStar^2 by ring] at hh
  refine hh.congr' (.of_forall fun x => ?_)
  unfold V U radialTerm
  ring

theorem limit :
    Tendsto (fun s => shell (1/s) (lead limitSpeed 12) -
      principal (cPlus muStar) (bPlus muStar 0) s) atTop
      (𝓝 (base + 287/36*muStar^2)) := by
  have hh := ((((primitive_limit.comp outerRadius_large).add
    (fieldTerm_limit.comp outerRadius_large)).add fluxTerm_limit).add radialTerm_limit).add
      ((ratio_limit.log one_ne_zero).const_mul (2*bPlus muStar 0))
  rw [log_one,show base+13/3*muStar^2+31/18*muStar^2+23/12*muStar^2+
      2*bPlus muStar 0*0 = base+287/36*muStar^2 by ring] at hh
  refine hh.congr' ?_
  filter_upwards [eventually_gt_atTop 0,outerRadius_large.eventually (eventually_ge_atTop 12)]
    with s hs hr
  have hp : 0 < outerRadius s := by linarith
  have hl := outer_coord hs
  rw [coordinate_right (by linarith : 2 ≤ outerRadius s)] at hl
  have he := shell_eq hr
  rw [hl] at he
  rw [he]
  simp only [Function.comp_apply,fieldTerm,fluxTerm,radialTerm,ratio,primitive,factor,principal,
    log_div hp.ne' hs.ne',Outer.drift,cPlus,bPlus]
  ring

end HawkingRadiation.ReferenceWave.OuterEnd
