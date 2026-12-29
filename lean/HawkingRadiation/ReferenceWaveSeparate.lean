import HawkingRadiation.ReferenceWaveInnerMode
import HawkingRadiation.ReferenceWaveOuterEnd
import HawkingRadiation.ReferenceWaveL1
import HawkingRadiation.StaticPart
import HawkingRadiation.PlanckResponse

/-! # Separating the response into static and frequency-dependent terms -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave
open Transfer

theorem scale_static {f g : ℝ → ℝ} {M V c d k : ℝ} (l : ℝ)
    (hf : ∀ y, f y = k^2*g y) (hv : M = k^2*V) (hc : c = k^2*d) :
    staticPart f l M c = k^2*staticPart g l V d := by
  have he (y : ℝ) : f y-c/y = k^2*(g y-d/y) := by rw [hf,hc]; ring
  unfold staticPart
  simp_rw [he,integral_const_mul]
  rw [hv,hc]
  ring

namespace Outer

theorem scale_velocity (m k y : ℝ) : velocity0 m k y = k*velocity0 m 1 y := by
  have hh (x : ℝ) : -(k*x^2)/schwarzschild m x = k*(-(1*x^2)/schwarzschild m x) := by ring
  unfold velocity0
  simp_rw [hh,intervalIntegral.integral_const_mul]
  ring

theorem scale_field (m k y : ℝ) : field0 m k y = k^2*field0 m 1 y := by
  have hh (x : ℝ) : k*velocity0 m k x/schwarzschild m x =
      k^2*(1*velocity0 m 1 x/schwarzschild m x) := by rw [scale_velocity m k]; ring
  unfold field0
  simp_rw [hh,intervalIntegral.integral_const_mul]

theorem scale_part (m k : ℝ) :
    staticPart (density0 m k) 12 (k^2) (drift k m) =
      k^2*staticPart (density0 m 1) 12 1 (drift 1 m) := by
  apply scale_static _ _ (by ring) (by unfold drift; ring)
  intro y
  rw [density0,scale_field m k,density0]
  ring

end Outer

namespace Inner

theorem scale_part (A b k : ℝ) :
    staticPart (density0 A b k) (1/A) (4*k^2/A) (drift A b k) =
      k^2*staticPart (density0 A b 1) (1/A) (4/A) (drift A b 1) := by
  apply scale_static _ _ (by ring) (by unfold drift; ring)
  intro y
  unfold density0
  ring

theorem scale_edge (g : ℝ → ℝ) (k : ℝ) : edgePart g k = k^2*edgePart g 1 := by
  have he (x : ℝ) : 4*x^3*(k*middle g x)^2 = k^2*(4*x^3*(1*middle g x)^2) := by ring
  unfold edgePart
  simp_rw [he,intervalIntegral.integral_const_mul]
  ring

end Inner

def geometric (m A b : ℝ) (g : ℝ → ℝ) :=
  m*staticPart (Outer.density0 m 1) 12 1 (Outer.drift 1 m) - 12^2 +
    Inner.edgePart g 1 +
    staticPart (Inner.density0 A b 1) (1/A) (4/A) (Inner.drift A b 1) - 2

def joint (m A M : ℝ) :=
  2*(M-2*m-4/A) - 4 - 287/36*m^2 - 6/A^2

variable {m A b M k : ℝ} {g : ℝ → ℝ}

theorem separate (hA : 0 < A) (hk : 0 < k) (m b : ℝ) (g : ℝ → ℝ) :
    response m A b g k =
      k^2*geometric m A b g +
      m^2*k^2*(419/36-11/3*(eulerMascheroniConstant+log (2*k))+π^2/3) +
      (18*k^2/A^2 + 8*k^2*b/A - 6*k*(4*π)/A^2*Finite.sineFactor (Inner.scaleRatio k)) +
      Inner.drift A b k*(-log (4*π)-Finite.cosineSeries (Inner.scaleRatio k)) +
      16*k^2/A^2*Finite.riccatiLimit (Inner.scaleRatio k) +
      4*m*π*k^2/A*Finite.sineFactor (Inner.scaleRatio k) := by
  rw [response,Outer.finitePart,Outer.integralPart,regular_split,Outer.fixed_coefficient m hk,
    Outer.scale_part,Inner.finitePart,Inner.denominatorPart,Inner.scale_edge,Inner.integralPart,
    regular_split,Inner.fixed_coefficient hA b hk,Inner.scale_part,Inner.loss_formula hk,
    Inner.endpoint,Inner.initial,geometric]
  ring

theorem collect (hA : 0 < A) (hk : 0 < k) (hm : geometric m A b g = joint m A M) :
    response m A b g k + logTerm m A b*k^2*log (4*π) =
      (2*π)^2*Finite.response m A b M (k/(2*π)) := by
  have he : log (2*k) = log (4*π) + log (k/(2*π)) := by
    rw [← log_mul (by positivity) (by positivity),show 4*π*(k/(2*π)) = 2*k by field_simp; ring]
  rw [separate hA hk,hm,he,Inner.scaleRatio,joint,Finite.response,Inner.drift,logTerm,
    Finite.bPlus,Finite.bMinus,Finite.cMinus,Finite.cPlus]
  field_simp
  ring

end HawkingRadiation.ReferenceWave
