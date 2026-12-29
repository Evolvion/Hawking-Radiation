import HawkingRadiation.PrecisionArcData

/-! # Residuals of the optical quadrature -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open Poly

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def redError := red.diff - (gl.diff-nl.diff)*red
def areaError := area.diff - C 4*nl.diff*area

def opticalError := C 8*optical.diff*(root*root-root+arg) +
  (C 8*root.diff+root*(C 8*nl.diff))*red

def integralError := C 8*integralPoly.diff -
  optical*(root*root)*(root*root)*area*(C 8*optical.diff)

theorem red_ok : small redError 22 = true := by decide +kernel
theorem area_ok : small areaError 22 = true := by decide +kernel
theorem optical_ok : small opticalError 22 = true := by decide +kernel
theorem integral_ok : small integralError 22 = true := by decide +kernel

theorem red_box : bounded (red - C 1) 3 100 = true := by decide +kernel
theorem area_box : bounded (area - C 1) 1 5 = true := by decide +kernel
theorem optical_box : bounded optical 53 100 = true := by decide +kernel
theorem optical_dbox : bounded (C 8*optical.diff) 51 100 = true := by decide +kernel

variable {c : ℝ}

theorem red_range (hc : c ∈ Icc (0:ℝ) (1/4)) : red.atC c ∈ Icc 0.97 1.03 := by
  have hh := bounded_spec red_box (by decide) (normalize hc)
  simp only [eval_sub,eval_C,Int.cast_one,Nat.cast_ofNat,abs_le] at hh
  unfold atC
  constructor <;> linarith only [hh.1,hh.2]

theorem area_range (hc : c ∈ Icc (0:ℝ) (1/4)) : area.atC c ∈ Icc 0.8 1.2 := by
  have hh := bounded_spec area_box (by decide) (normalize hc)
  simp only [eval_sub,eval_C,Int.cast_one,Nat.cast_one,Nat.cast_ofNat,abs_le] at hh
  unfold atC
  constructor <;> linarith only [hh.1,hh.2]

theorem optical_range (hc : c ∈ Icc (0:ℝ) (1/4)) : |optical.atC c| ≤ 53/100 := by
  simpa only [atC,Nat.cast_ofNat] using bounded_spec optical_box (by decide) (normalize hc)

theorem optical_drange (hc : c ∈ Icc (0:ℝ) (1/4)) : |8 * optical.diff.atC c| ≤ 51/100 := by
  simpa only [atC,eval_mul,eval_C,Int.cast_ofNat,Nat.cast_ofNat]
    using bounded_spec optical_dbox (by decide) (normalize hc)

theorem red_res (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |red.diff.atC c-(gl.diff.atC c-nl.diff.atC c)*red.atC c| ≤ 1/10^22 := by
  simpa only [atC,redError,eval_mul,eval_sub] using small_spec red_ok (normalize hc)

theorem area_res (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |area.diff.atC c-4*nl.diff.atC c*area.atC c| ≤ 1/10^22 := by
  simpa only [atC,areaError,eval_mul,eval_sub,eval_C,Int.cast_ofNat]
    using small_spec area_ok (normalize hc)

theorem optical_res (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |8*optical.diff.atC c*(root.atC c*root.atC c-root.atC c+c) +
      (8*root.diff.atC c+root.atC c*(8*nl.diff.atC c))*red.atC c| ≤ 1/10^22 := by
  simpa only [atC,opticalError,eval_mul,eval_sub,eval_add,eval_arg,eval_C,Int.cast_ofNat]
    using small_spec optical_ok (normalize hc)

theorem integral_res (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |8*integralPoly.diff.atC c-optical.atC c*root.atC c^4*area.atC c*
      (8*optical.diff.atC c)| ≤ 1/10^22 := by
  rw [show root.atC c^4 = root.atC c*root.atC c*(root.atC c*root.atC c) by ring]
  simpa only [atC,integralError,eval_mul,eval_sub,eval_C,Int.cast_ofNat,mul_assoc]
    using small_spec integral_ok (normalize hc)

end HawkingRadiation.Precision.Harmonic
