import HawkingRadiation.BinetPlanck
import HawkingRadiation.Coefficients
import HawkingRadiation.SupportMoment
import HawkingRadiation.Minimum
import HawkingRadiation.QuantileLimit

/-! # The common normalization of the power and the spectrum

The inverse temperatures in the two integral calculations differ by
2π. This module changes variables in the improper integrals. It also
identifies the mass/lapse slope with the integrated spectral correction.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support

private theorem scale_moment (j : ℕ) :
    (∫ k in Ioi 0, k^j * Spectrum.p k) = (2 * π)^(j+4) *
    ∫ a in Ioi 0, a^(j+3) * Finite.occupation a := by
  let f := fun k : ℝ => k^j * Spectrum.p k
  have hc := integral_comp_mul_left_Ioi' f 0 (show 0 < 2*π by positivity)
  rw [mul_zero, smul_eq_mul] at hc
  change (∫ k in Ioi 0, f k) = _
  rw [← hc, ← integral_const_mul, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  unfold f Spectrum.p Finite.occupation
  rw [mul_pow, pow_add, pow_add]
  ring

theorem planck_mass : Spectrum.mass = π^4/15 := by
  have h := scale_moment 0
  norm_num [Finite.planck_third] at h
  unfold Spectrum.mass
  rw [h]
  ring

theorem planck_mean : Spectrum.mean = 360 * zetaFive / π^4 := by
  have h := scale_moment 1
  norm_num [Finite.planck_fourth] at h
  unfold Spectrum.mean Spectrum.average
  simp only [id_eq, h, planck_mass]
  change ((2*π)^5 * (3*zetaFive/(4*π^5))) / (π^4/15) = _
  field_simp
  ring

theorem planck_mean_square : Spectrum.meanSquare = 40 * π^2 / 21 := by
  have h := scale_moment 2
  norm_num [Finite.planck_fifth] at h
  unfold Spectrum.meanSquare Spectrum.average Spectrum.square
  rw [h, planck_mass]
  field_simp
  ring

theorem moment_eq : seriesMoment = π * Spectrum.mean := by
  rw [planck_mean, seriesMoment]
  field_simp

theorem slope_eq_cost (μ A : ℝ) :
    Spectrum.powerSlope μ A = cost seriesMoment μ A / (4 * π) := by
  rw [moment_eq, Spectrum.powerSlope, Spectrum.delta, cost]
  rw [eq_div_iff (by positivity : 4*π ≠ 0)]
  ring

theorem slope_eq_sigma (μ A : ℝ) :
    Spectrum.powerSlope μ A = Finite.sigma μ A (180 * zetaFive / π^5) := by
  have hc : 2 * π^2 * (180 * zetaFive / π^5) = seriesMoment := by
    unfold seriesMoment
    field_simp
    ring
  rw [slope_eq_cost, Finite.sigma_eq, hc, cost]

/-- Average with probability density 15 p(k)/π⁴. -/
theorem integrated_slope (μ A : ℝ) :
    (∫ k in Ioi 0, Spectrum.correction μ A k * (15*Spectrum.p k/π^4)) =
    cost seriesMoment μ A / (4*π) := by
  have he (k : ℝ) : Spectrum.correction μ A k * (15*Spectrum.p k/π^4) =
      (15/π^4)*(Spectrum.correction μ A k * Spectrum.p k) := by ring
  simp_rw [he]
  rw [integral_const_mul, Spectrum.correction_total, planck_mass, slope_eq_cost]
  field_simp

/-- The probability-normalized power associated to a spectral factor. -/
def luminosity (D : ℝ → ℝ) := Spectrum.total D / Spectrum.mass

theorem luminosity_slope {τ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {μ A : ℝ}
    (h : Spectrum.SpectralLimit τ D μ A) :
    Tendsto (fun n => (luminosity (D n) - 1) / τ n) atTop
      (𝓝 (cost seriesMoment μ A / (4*π))) := by
  have hm := Spectrum.mass_pos
  have hlim := h.total_limit.div_const Spectrum.mass
  rw [mul_div_cancel_right₀ _ hm.ne', slope_eq_cost] at hlim
  apply hlim.congr'
  filter_upwards with n
  unfold luminosity
  rw [div_sub_one hm.ne', div_right_comm]

end HawkingRadiation
