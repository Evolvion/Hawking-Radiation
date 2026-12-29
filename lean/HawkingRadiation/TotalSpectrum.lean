import HawkingRadiation.AngularFeasible
import HawkingRadiation.SpectralTests
import HawkingRadiation.ColdPhysical

/-! # The full angular spectrum at first-order equality

The ordinary sum gives an almost-everywhere representative of the
angular series. Its integral agrees with the extended formulation.
-/

open Filter Set Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace Angular

def totalSpectrum (e : Exterior) (k : ℝ) :=
  exteriorSpectrum e k + higher (spectrum e) (horizonScale e*k)

theorem total_ge_sphere (e : Exterior) (k : ℝ) (hk : 0 < k) :
    exteriorSpectrum e k ≤ totalSpectrum e k :=
  le_add_of_nonneg_right (higher_nonneg _ (mul_pos (horizonScale_pos e) hk))

theorem total_pos (e : Exterior) {k : ℝ} (hk : 0 < k) : 0 < totalSpectrum e k := by
  have hh := ((exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk).1
  exact (pos_of_mul_pos_right hh (by positivity)).trans_le (total_ge_sphere e k hk)

theorem total_integrable (e : Exterior) : FinitePower (totalSpectrum e) := by
  simp only [FinitePower,totalSpectrum,add_mul]
  exact (exteriorSpectrum_integrable e).add (finite_eq (extended_finite e)).1

theorem total_luminosity (e : Exterior) : luminosity (totalSpectrum e) = power e := by
  rw [luminosity_integral,power,totalP,luminosity_integral]
  simp only [totalSpectrum,add_mul]
  exact integral_add (exteriorSpectrum_integrable e) (finite_eq (extended_finite e)).1

theorem total_extended (e : Exterior) :
    ENNReal.ofReal (luminosity (totalSpectrum e)) = extendedPower e := by
  rw [total_luminosity,extended_eq_power]

theorem angular_error (e : Exterior) :
    (∫ k in Ioi 0, |totalSpectrum e k - exteriorSpectrum e k| * weight k) =
      power e - sphericalPower e := by
  rw [power,totalP,sphericalPower,add_sub_cancel_left]
  refine setIntegral_congr_fun measurableSet_Ioi (fun k hk => ?_)
  dsimp only [totalSpectrum]
  rw [add_sub_cancel_left,abs_of_nonneg (higher_nonneg _ (mul_pos (horizonScale_pos e) hk))]

end Angular

namespace Cold

variable {e : ℕ → Exterior} (h : Cold e)
include h

theorem angular_first_order : Lower (slope e (Angular.power ∘ e)) sigmaStar :=
  h.total (.of_forall fun _ => Angular.power_ge _)

theorem spherical_of_total (he : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar)) :
    Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar) :=
  h.spherical_limit (.of_forall fun _ => Angular.power_ge _) he

/-- At the sharp total-power slope, the two spectra have identical
first variations, with no assumption on the asymptotic mass. -/
theorem angular_rigidity (he : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar)) :
    Spectrum.SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar ∧
    Spectrum.SpectralLimit (fun n => (e n).τ) (Angular.totalSpectrum ∘ e) muStar AStar := by
  refine ⟨(h.rigidity (h.spherical_of_total he)).2.2,?_⟩
  apply h.total_spectrum (fun n => Angular.total_ge_sphere (e n))
    (fun n => Angular.total_integrable (e n))
  simpa only [Function.comp_def,Angular.total_luminosity] using he

theorem higher_negligible (he : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => (∫ k in Ioi 0, |Angular.totalSpectrum (e n) k -
      exteriorSpectrum (e n) k| * weight k)/(e n).τ) atTop (𝓝 0) := by
  have hh := he.sub (h.spherical_of_total he)
  rw [sub_self] at hh
  refine hh.congr' (.of_forall fun n => ?_)
  simp only [Angular.angular_error,slope,Function.comp_apply,← sub_div,sub_sub_sub_cancel_right]

end Cold
end HawkingRadiation
