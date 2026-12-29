import HawkingRadiation.ChargedAngular
import HawkingRadiation.SpectralRatios

/-! # Spectral expansion and quantile ratios for the charged comparison -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open HawkingRadiation.Uniform Spectrum

namespace Charged

def finiteCoefficient := (17 + (22-4*π^2/3)*Finite.h - 24*Finite.dZero)/4

theorem sphere_shape :
    Shape (exteriorSpectrum ∘ exterior) 2 1 (20/7) finiteCoefficient spectralPart := by
  apply Shape.of_planck (fun _ => Density.sphere _) _ spectral_integrable spectral_l1
  rw [slope_eq_cost,charged_slope]
  exact charged_spherical_expansion

theorem all_shape :
    Shape (Angular.totalSpectrum ∘ exterior) 2 1 (20/7) finiteCoefficient spectralPart := by
  refine sphere_shape.transfer (fun _ => Density.angular _)
    (fun _ => Angular.total_ge_sphere _) ?_
  simp only [Function.comp_apply,Angular.total_luminosity]
  exact angular_limit

end Charged

/-- Either one of the two measured energy spectra. -/
def channel (D : Exterior → ℝ → ℝ) : Prop :=
  D = exteriorSpectrum ∨ D = Angular.totalSpectrum

namespace channel

variable {D : Exterior → ℝ → ℝ} (h : channel D)
include h

theorem density (e : Exterior) : Density (D e) := by
  rcases h with rfl | rfl
  · exact Density.sphere e
  · exact Density.angular e

theorem charged_shape : Shape (D ∘ Charged.exterior) 2 1 (20/7)
    Charged.finiteCoefficient Charged.spectralPart := by
  rcases h with rfl | rfl
  · exact Charged.sphere_shape
  · exact Charged.all_shape

theorem charged_ratios {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : u < v) :
    let x := quantile u hu
    let y := quantile v hv
    let c := 20/7*(R2 y-R2 x)
    0 < c ∧
    Tendsto (fun τ => ((energyQuantile (D (Charged.exterior τ)) v /
      energyQuantile (D (Charged.exterior τ)) u) / (y/x) - 1) / logScale τ)
        (𝓝[>] 0) (𝓝 c) := by
  refine ⟨widthLogSlope_pos (by norm_num) (quantile_spec hu).1 (quantile_lt hu hv huv),?_⟩
  simpa only [Function.comp_apply,widthSlope_RN,mul_zero,sub_zero] using h.charged_shape.ratio hu hv

end channel

end HawkingRadiation
