import HawkingRadiation.FiniteEnclosures
import HawkingRadiation.FiniteResiduals
import HawkingRadiation.FiniteTail
import HawkingRadiation.FiniteLog
import HawkingRadiation.FiniteIntegral

/-!
Quadratic terms in the cold expansion. The numerical interval arguments use
the explicitly stated geometric and spectral input intervals. The thermal
averages, normalized Binet correction, and complex quadratic series require
no numerical assumptions.
-/
noncomputable section
namespace HawkingRadiation.Finite

open MeasureTheory Set Real Filter
open scoped Topology

theorem average_log :
    average (fun a => a^2 * (log a + eulerMascheroniConstant)) = dZero := by
  unfold average
  rw [← logMoment]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  ring

/-- The normalized sum of all finite contributions, retaining the regularized
symmetrized Binet integral. Only the Binet correction depends on ε. -/
def thermalContributions (μ A b ν M ε : ℝ) :=
  let p := cPlus μ
  let q := cMinus A
  let D := average (fun a => a^2*(log a + eulerMascheroniConstant))
  let J := (∫ x, binetKernel x.1 x.2 ε ∂binetMeasure.prod binetMeasure) /
    (∫ a in Ioi 0, a^3 * occupation a)
  let U := average (fun a => a^2)
  let S := average (fun a => a*sineFactor a)
  2*π*(-(μ/(2*A)))*average (fun a => a) + (2*(M-p-q)-4)*U
    + 2*bPlus μ ν*(U-D) + 2*bMinus A b*(U-(D+J)-S) + 2*q*b*S
    + π/2*p*q*average (fun a => a^2*sineFactor a)
    + (p^2+q^2)*π^2*U/12
    + q^2*(-1/4 + π^2/4*average (fun a => a^2/(sinh (π*a))^2))

theorem tendsto_thermalContributions (μ A b ν M : ℝ) :
    Tendsto (thermalContributions μ A b ν M) (𝓝 0)
      (𝓝 (4*gamma μ A b ν M meanA dZero)) := by
  have he (ε : ℝ) : thermalContributions μ A b ν M ε =
      4*gamma μ A b ν M meanA dZero +
      2*bMinus A b*(1/12 -
        (∫ x, binetKernel x.1 x.2 ε ∂binetMeasure.prod binetMeasure) /
        (∫ a in Ioi 0, a^3 * occupation a)) := by
    rw [gamma_eq_contributions]
    unfold thermalContributions contributions
    rw [average_log, average_second, average_first, average_sine_first,
        average_sine_second, average_hyperbolic]
    ring
  have ht := ((planck_binet_correction.const_sub (1/12)).const_mul
    (2*bMinus A b)).const_add (4*gamma μ A b ν M meanA dZero)
  rw [sub_self, mul_zero, add_zero] at ht
  exact ht.congr' (Eventually.of_forall fun ε => (he ε).symm)

end HawkingRadiation.Finite
