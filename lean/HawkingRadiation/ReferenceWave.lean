import HawkingRadiation.ReferenceWaveIntegrated

/-! # Attainment by the prescribed-temperature reference exteriors

The selected profiles need not depend continuously on temperature.
Only geometric estimates available for every sufficiently small
temperature enter the scattering calculation.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open HawkingRadiation.Uniform

namespace ReferenceWave

theorem reference_limits :
    Tendsto (fun τ => (reference τ).A 1) (𝓝[>] (0:ℝ)) (𝓝 AStar) ∧
    Tendsto (fun τ => (reference τ).Mg 6) (𝓝[>] (0:ℝ)) (𝓝 muStar) := by
  obtain ⟨K,_,hk⟩ := reference_rates (le_refl 6)
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hh := (ht.pow 2).const_mul K
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero] at hh
  constructor
  · rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hk,Angular.reference_matching] with τ hu hv
    obtain ⟨_,_,h⟩ := hv
    rw [Real.dist_eq,← (h.core (101/100) (by norm_num)).2]
    exact hu.1
  · have hu : Tendsto (fun τ => (reference τ).Mg 6-muStar*(1-τ/(2*AStar)))
        (𝓝[>] (0:ℝ)) (𝓝 0) :=
      (tendsto_zero_iff_abs_tendsto_zero _).mpr (tendsto_const_nhds.squeeze' hh
        (.of_forall fun _ => abs_nonneg _) (hk.mono fun _ h => h.2))
    have hv := hu.add (((ht.div_const (2*AStar)).const_sub 1).const_mul muStar)
    simpa only [zero_div,sub_zero,mul_one,zero_add,sub_add_cancel] using hv

theorem reference_eventually :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), (reference τ).τ = τ ∧
      ∃ δ, Profile (reference τ) (horizonScale (reference τ)) (AStar/2)
        δ ((reference τ).Mg 6) := by
  filter_upwards [reference_temperature,Angular.reference_matching] with τ ht hm
  obtain ⟨δ,μ,h⟩ := hm
  have hp : Profile (reference τ) (horizonScale (reference τ)) (AStar/2) δ μ :=
    ⟨h,by unfold horizonScale; field_simp⟩
  exact ⟨ht,δ,(hp.mass_eq (le_refl 6)).symm ▸ hp⟩

theorem sequence {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝[>] 0)) :
    Tendsto (fun n => (luminosity (exteriorSpectrum (reference (τ n)))-1)/τ n)
      atTop (𝓝 sigmaStar) ∧
    ∀ k, 0 < k → Tendsto (fun n => (exteriorSpectrum (reference (τ n)) k - 1)/τ n)
      atTop (𝓝 (Spectrum.correction muStar AStar k)) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually reference_eventually)
  let e (n : ℕ) := reference (τ (n+j))
  have hs (n : ℕ) : (e n).τ = τ (n+j) := (hj _ (Nat.le_add_left _ _)).1
  choose δ hd using fun n => (hj (n+j) (Nat.le_add_left _ _)).2
  have hx := ht.comp (tendsto_add_atTop_nat j)
  have hp : Tendsto (fun n => horizonScale (e n)) atTop (𝓝 0) := by
    have hu := (tendsto_nhdsWithin_iff.mp hx).1.div_const (4*π)
    rw [zero_div] at hu
    apply hu.congr'
    filter_upwards with n
    rw [horizonScale,hs]
    rfl
  have ha : Tendsto (fun n => (e n).A 1) atTop (𝓝 AStar) := reference_limits.1.comp hx
  have hm : Tendsto (fun n => (e n).Mg 6) atTop (𝓝 muStar) := reference_limits.2.comp hx
  have hh := matched (e := e) hd hp ha AStar_pos hm (fun n => exteriorSpectrum_physical (e n))
  constructor
  · apply (tendsto_add_atTop_iff_nat j).mp
    apply hh.1.congr'
    filter_upwards with n
    rw [hs]
  · intro k hk
    apply (tendsto_add_atTop_iff_nat j).mp
    apply (hh.2 k hk).congr'
    filter_upwards with n
    rw [hs]

end ReferenceWave

/-- Sharp upper slope, evaluated on the physical spherical spectrum of
the smooth reference family at its prescribed temperature. -/
theorem reference_spherical_slope :
    Tendsto (fun τ => (luminosity (exteriorSpectrum (reference τ))-1)/τ)
      (𝓝[>] (0:ℝ)) (𝓝 sigmaStar) :=
  tendsto_iff_seq_tendsto.mpr fun _ ht => (ReferenceWave.sequence ht).1

theorem reference_spectral_slope {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => (exteriorSpectrum (reference τ) k - 1)/τ)
      (𝓝[>] (0:ℝ)) (𝓝 (Spectrum.correction muStar AStar k)) :=
  tendsto_iff_seq_tendsto.mpr fun _ ht => (ReferenceWave.sequence ht).2 k hk

end HawkingRadiation
