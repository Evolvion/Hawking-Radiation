import HawkingRadiation.TinyWall
import HawkingRadiation.HotPhysicalExterior
import HawkingRadiation.FirstOrder

/-!
# Dyadic compactness for the canonical physical spectrum

The optical square-sum holds for the actual exterior before a wall is
chosen. No assumptions on resolvents, comparison waves or auxiliary cuts
enter the extraction.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform

open Transfer

variable {e : ℕ → Exterior} {K : ℝ}

theorem physical_dyads (E : Exterior) (ht : horizonScale E < 1) (s : Finset ℕ)
    (hs : Fits (horizonScale E) 1 s) :
    ∑ j ∈ s, min 1 (Transfer.length (thermal E (horizonScale E)) (start j)^2) ≤
      181440 * exp 5 * (luminosity (exteriorSpectrum E) * Spectrum.mass) := by
  have hp := horizonScale_pos E
  have hg := thermal_speed E hp
  have hd := exteriorSpectrum_physical E
  have hb : OnBand (thermal E (horizonScale E)) (horizonScale E) (exteriorSpectrum E) := by
    intro k hk
    have hk' := zero_lt_one.trans_le hk.1
    obtain ⟨P,Q,ho,hi,_⟩ := hd k hk'
    exact ⟨P,Q,ho,hi,hd.eq_wave hg hp hk' ho hi ht⟩
  have hi : IntegrableOn (fun k => exteriorSpectrum E k * Spectrum.p k) (Ioi 0) := by
    refine ((exteriorSpectrum_integrable E).integrable.const_mul (π^4/15)).congr ?_
    exact Eventually.of_forall fun k => by unfold weight; field_simp
  have hn (k : ℝ) (hk : 0 < k) : 0 ≤ exteriorSpectrum E k :=
    (pos_of_mul_pos_right (show 0 < 4*horizonScale E^2*k^2*exteriorSpectrum E k from
      (hd.transmission_bounds hp k hk).1) (by positivity)).le
  have hm : Spectrum.mass ≠ 0 := by rw [planck_mass]; positivity
  rw [luminosity,div_mul_cancel₀ _ hm]
  exact dyadic_bound hb hg hp ht hi hn s hs

/-- The selected sequence has wall radii exactly 2⁻ⁿ. -/
theorem tiny_of_bounded (ht : Tendsto (horizonScale ∘ e) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, luminosity (exteriorSpectrum (e n)) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TinyWall (e ∘ φ) (horizonScale ∘ e ∘ φ) id := by
  apply TinyWall.select (K := 181440 * exp 5 * (K * Spectrum.mass)) ht
    (fun n => horizonScale_pos (e n))
  filter_upwards [ht.eventually_lt_const zero_lt_one,hk] with n hn hn' s hs
  have hm : 0 < Spectrum.mass := by rw [planck_mass]; positivity
  exact (physical_dyads _ hn s hs).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hn' hm.le) (by positivity))

theorem tiny_of_bounded_slope (ht : Tendsto (horizonScale ∘ e) atTop (𝓝 0))
    (hk : ∀ᶠ n in atTop, slope e (luminosity ∘ exteriorSpectrum ∘ e) n ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TinyWall (e ∘ φ) (horizonScale ∘ e ∘ φ) id := by
  apply tiny_of_bounded (K := 1 + |K|) ht
  filter_upwards [hk] with n hn
  have hp := (e n).temperature
  change (luminosity (exteriorSpectrum (e n)) - 1)/(e n).τ ≤ K at hn
  have hu := (div_le_iff₀ hp.1).mp hn
  linarith only [hu,mul_le_mul_of_nonneg_right (le_abs_self K) hp.1.le,
    mul_le_of_le_one_right (abs_nonneg K) hp.2]

end HawkingRadiation.Uniform
