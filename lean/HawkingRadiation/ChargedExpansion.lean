import HawkingRadiation.ChargedAverage

/-! # The physical spherical Reissner–Nordström benchmark

The exterior is charged at the prescribed dimensionless temperature.
The finite coefficient here uses the logarithm of the inverse
dimensionless temperature, not that of the inverse thermal scale.
-/

open Filter Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

theorem Charged.regularized : ScatteringExpansion Charged.power 2 1 0 1 9 := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  refine ⟨_,ht,?_⟩
  have hh := ((Finite.tendsto_thermalContributions 2 1 0 1 9).comp ht).div_const 4
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hh
  have hl := Tendsto.sub Charged.power_limit hh
  rw [sub_self] at hl
  apply hl.congr'
  filter_upwards with τ
  rw [Function.comp_apply,quadraticPart,Finite.average_second,Finite.h,slope_eq_sigma,
    Finite.sigma_RN,Finite.bPlus,Finite.bMinus,Finite.cMinus]
  ring

theorem charged_spherical_expansion :
    Expansion (fun τ => luminosity (Uniform.exteriorSpectrum (Charged.exterior τ)))
      3 (20/7) ((17 + (22-4*π^2/3)*Finite.h - 24*Finite.dZero)/4) :=
  Charged.regularized.RN

end HawkingRadiation
