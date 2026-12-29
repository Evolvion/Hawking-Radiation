import HawkingRadiation.ChargedStatic
import HawkingRadiation.ChargedL1

/-! # Identification of the finite charged spectral coefficient -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

theorem scale_velocity (k y : ℝ) : velocity0 k y = k*velocity0 1 y := by
  have hh (x : ℝ) : -(k*x^2)/Layer.RN 0 x = k*(-(1*x^2)/Layer.RN 0 x) := by ring
  unfold velocity0
  simp_rw [hh,intervalIntegral.integral_const_mul]
  ring

theorem scale_field (k y : ℝ) : field0 k y = k^2*field0 1 y := by
  have hh (x : ℝ) : k*velocity0 k x/Layer.RN 0 x =
      k^2*(1*velocity0 1 x/Layer.RN 0 x) := by rw [scale_velocity k]; ring
  unfold field0
  simp_rw [hh,intervalIntegral.integral_const_mul]

theorem scale_part (k : ℝ) :
    staticPart (density0 k) 12 (2*k^2) (12*k^2) = k^2*staticPart (density0 1) 12 2 12 := by
  apply scale_static _ _ (by ring) (by ring)
  intro y
  rw [density0,scale_field k,density0]
  ring

variable {k : ℝ}

theorem fixed_coefficient (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, density1 k x-12*k^2/x) + (∫ x in Ioi 1, density1 k x) =
    k^2*(41-12*(eulerMascheroniConstant+log (2*k))-8*π^2/3) := by
  have he (x : ℝ) : density1 k x-12*k^2/x =
      2*(Outer.density1 2 k x-Outer.drift k 2/x)-8*(pole k x-k^2/3/x) := by
    unfold density1 Outer.drift
    ring
  simp_rw [he]
  rw [intervalIntegral.integral_sub ((Outer.near_integrable 2 hk).const_mul 2)
      ((pole_near hk).const_mul 8),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  unfold density1
  rw [integral_sub ((Outer.tail_integrable 2 hk).const_mul 2)
      ((pole_far hk).const_mul 8),integral_const_mul,integral_const_mul]
  linarith only [Outer.fixed_coefficient 2 hk,pole_value hk]

theorem separate (hk : 0 < k) :
    response k =
      k^2*staticMoment +
      k^2*(41-12*(eulerMascheroniConstant+log (2*k))+4*π^2/3) +
      (18*k^2 - 6*k*(4*π)*Finite.sineFactor (Inner.scaleRatio k)) +
      12*k^2*(-log (4*π)-Finite.cosineSeries (Inner.scaleRatio k)) +
      16*k^2*Finite.riccatiLimit (Inner.scaleRatio k) +
      8*π*k^2*Finite.sineFactor (Inner.scaleRatio k) := by
  rw [response,outerPart,integralPart,regular_split,fixed_coefficient hk,
    scale_part,Inner.finitePart,Inner.denominatorPart,Inner.scale_edge,Inner.integralPart,
    regular_split,Inner.fixed_coefficient zero_lt_one 0 hk,Inner.scale_part,Inner.loss_formula hk,
    Inner.endpoint,Inner.initial,staticMoment,inner_drift,inner_drift]
  norm_num
  ring

/-- The extra charged pole shifts the Schwarzschild response by the
Planck logarithmic moment. -/
def chargePart (a : ℝ) := 2/3*a^2*(1-log a-eulerMascheroniConstant)

theorem collect (hk : 0 < k) :
    response k+24*k^2*log (4*π) = (2*π)^2*(Finite.response 2 1 0 9 (k/(2*π)) -
      4*chargePart (k/(2*π))) := by
  have he : log (2*k) = log (4*π) + log (k/(2*π)) := by
    rw [← log_mul (by positivity) (by positivity),show 4*π*(k/(2*π)) = 2*k by field_simp; ring]
  rw [separate hk,static_value,he,Inner.scaleRatio,Finite.response,chargePart,
    Finite.bPlus,Finite.bMinus,Finite.cMinus,Finite.cPlus]
  field_simp
  ring

theorem spectralPart_eq (hk : 0 < k) :
    spectralPart k = closedPart 2 1 0 9 k - chargePart (k/(2*π)) := by
  rw [spectralPart,spectralLog,planck_mean_square,closedPart,
    show response k = _ from eq_sub_of_add_eq (collect hk)]
  field_simp
  ring

end HawkingRadiation.Charged
