import HawkingRadiation.SharpExpansion
import HawkingRadiation.SpectralVariation

/-! # The logarithmic width of the smooth recovery spectra -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open HawkingRadiation.Uniform ReferenceWave Spectrum

theorem kappa_positive : 0 < kappaStar bStar := by
  have ha := AStar_pos
  have hm := muStar_pos
  have hl := lead_positive (r:=2) le_rfl
  have hh : 0 < Finite.bMinus AStar bStar := by
    rw [Finite.bMinus,Finite.cMinus,shift_eq]
    field_simp
    nlinarith
  unfold kappaStar Finite.kappa
  have hp : 0 < Finite.bPlus muStar 0 := by unfold Finite.bPlus; rw [mul_zero,zero_div,sub_zero]; positivity
  positivity

theorem spherical_shape : Shape (exteriorSpectrum ∘ reference) muStar AStar
    (kappaStar bStar) finiteStar spectralPart := by
  apply Shape.of_planck (fun _ => Density.sphere _) _ spectral_integrable reference_spectral_l1
  rw [slope_eq_cost]
  exact reference_spherical_expansion

theorem total_shape : Shape (Angular.totalSpectrum ∘ reference) muStar AStar
    (kappaStar bStar) finiteStar spectralPart := by
  refine spherical_shape.transfer (fun _ => Density.angular _)
    (fun _ => Angular.total_ge_sphere _) ?_
  simp only [Function.comp_apply,Angular.total_luminosity]
  exact Angular.power_limit

theorem reference_ratios {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : u < v) :
    let x := quantile u hu
    let y := quantile v hv
    let linear := widthSlope muStar AStar x y
    let logarithmic := kappaStar bStar*(R2 y-R2 x)
    0 < linear ∧ 0 < logarithmic ∧
    ∀ D ∈ ({exteriorSpectrum, Angular.totalSpectrum} : Set (Exterior → ℝ → ℝ)),
      Tendsto (fun τ => ((energyQuantile (D (reference τ)) v /
        energyQuantile (D (reference τ)) u) / (y/x) - 1 - τ*linear) / logScale τ)
          (𝓝[>] 0) (𝓝 logarithmic) := by
  have hx := (quantile_spec hu).1
  have hy := quantile_lt hu hv huv
  refine ⟨widthSlope_pos muStar_lt hx hy,widthLogSlope_pos kappa_positive hx hy,?_⟩
  intro D hD
  simp only [mem_insert_iff,mem_singleton_iff] at hD
  rcases hD with rfl|rfl
  · exact spherical_shape.ratio hu hv
  · exact total_shape.ratio hu hv

end HawkingRadiation
