import HawkingRadiation.SharpCold
import HawkingRadiation.StabilityRate
import HawkingRadiation.DensityCoreTest

/-! # Reduction of the comparison at quadratic order

The first-order limit of a strict competitor is forced by the sharp
theorem. The radial comparison then needs a coarse estimate and a wave
estimate at a single outer cut. No geometric rates, existence of a
minimizer or spectral limiting law have to be assumed.
-/

open Filter Set Real MeasureTheory
open scoped Topology ENNReal
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform Density

variable {e : ℕ → Exterior} {ρ π₀ b M : ℝ}

namespace Competitor

variable (h : Competitor sphericalPower e)
include h

theorem cold_sequence : Cold e := (tendsto_nhdsWithin_iff.mp h.cold).1

theorem optimal_slope :
    Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar) := by
  apply h.cold_sequence.first_order.squeeze (reference_spherical_slope.comp h.cold)
  exact .of_forall fun n => div_le_div_of_nonneg_right
    (sub_le_sub (h.cheaper n).le (le_refl 1)) (e n).temperature.1.le

theorem core : CoreLimit e (horizonScale ∘ e) :=
  (h.cold_sequence.rigidity h.optimal_slope).1

theorem visible : VisibleMass e (horizonScale ∘ e) muStar :=
  (h.cold_sequence.rigidity h.optimal_slope).2.1

theorem mass (hρ : 60 ≤ ρ) : Tendsto (fun n => (e n).Mg ρ) atTop (𝓝 muStar) :=
  h.cold_sequence.fixed_mass h.optimal_slope hρ

theorem spectrum :
    Spectrum.SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar :=
  (h.cold_sequence.rigidity h.optimal_slope).2.2

theorem fixed (hρ : 60 ≤ ρ) (hc : Coarse e (horizonScale ∘ e) sphericalPower ρ) :
    Density.Fixed e (horizonScale ∘ e) ρ :=
  h.core.fixed_interval hρ (h.core.cut_rate h hc)

theorem bootstrap (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hc : Coarse e (horizonScale ∘ e) sphericalPower ρ)
    (hw : leadingError e (horizonScale ∘ e) sphericalPower ρ π₀) :
    Sharp e (horizonScale ∘ e) (startSeq ρ π₀ e (horizonScale ∘ e))
      (Density.paths ρ π₀ e (horizonScale ∘ e)) := by
  refine (h.fixed hρ hc).bootstrap h.core hρ hπ (h.core.ratio_rate hρ h hc) hw ?_
  intro n
  exact (sub_nonpos.mpr (h.cheaper n).le).trans
    (mul_nonneg (horizonScale_pos _).le (remainder_nonneg _ _))

theorem quadratic (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hc : Coarse e (horizonScale ∘ e) sphericalPower ρ)
    (hw : WaveDifference e (horizonScale ∘ e) sphericalPower ρ
      (fun n => inner ρ π₀ (horizonScale (e n)) (e n))
      (fun n => inner ρ π₀ (horizonScale (e n)) (reference (e n).τ))) :
    Lower (fun n => (sphericalPower (e n)-sphericalPower (reference (e n).τ))/(e n).τ^2) 0 := by
  have hh := (h.fixed hρ hc).comparison h.core hρ hπ (h.core.ratio_rate hρ h hc) hw
  have hl := hh.mul_nonneg (by positivity : 0 ≤ 1/(4*π)^2)
  rw [zero_mul] at hl
  apply hl.mono
  filter_upwards with n
  have ht := horizonScale_pos (e n)
  have he : (e n).τ = 4*π*horizonScale (e n) := h.core.scale n
  have hr := remainder_nonneg (e n) ρ
  simp only [Function.comp_apply]
  conv_rhs => rhs; rw [he]
  field_simp
  linarith only [mul_nonneg ht.le hr]

end Competitor

/-- The two wave estimates required at one common cut on a subsequence
of a competing family. The constant π₀ fixes the optical origin. -/
def CutComparison (e : ℕ → Exterior) (ρ π₀ : ℝ) : Prop :=
  Coarse e (horizonScale ∘ e) sphericalPower ρ ∧
  WaveDifference e (horizonScale ∘ e) sphericalPower ρ
    (fun n => inner ρ π₀ (horizonScale (e n)) (e n))
    (fun n => inner ρ π₀ (horizonScale (e n)) (reference (e n).τ))

def WaveEstimates : Prop :=
  ∀ e, Competitor sphericalPower e →
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ ρ ≥ 60, ∃ π₀ ≥ 0, CutComparison (e ∘ φ) ρ π₀

theorem WaveEstimates.sequential (hw : WaveEstimates) :
    SequentialComparison sphericalPower := by
  intro e h
  obtain ⟨φ,hφ,ρ,hρ,π₀,hπ,hc,hd⟩ := hw e h
  exact ⟨φ,hφ,(h.subseq hφ.tendsto_atTop).quadratic hρ hπ hc hd⟩

theorem WaveEstimates.relative (hw : WaveEstimates) :
    Tendsto (fun τ => (leastPower sphericalPower τ-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun τ => (leastPower Angular.power τ-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) ∧
    Tendsto (fun τ => ((extendedInfimum τ).toReal-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) := by
  have hh := hw.sequential
  have hl := hh.transfer (Q := sphericalPower) (fun _ _ => le_rfl) (by simp)
  have ht := hh.transfer (Q := Angular.power) (fun e _ => Angular.power_ge e) Angular.power_limit
  refine ⟨hl,ht,hl.squeeze' Angular.power_limit ?_ ?_⟩
  · filter_upwards [extended_bounds] with τ ha
    exact div_le_div_of_nonneg_right
      (sub_le_sub ha.2.1 (le_refl (sphericalPower (reference τ)))) (sq_nonneg _)
  filter_upwards [extended_bounds] with τ ha
  exact div_le_div_of_nonneg_right
    (sub_le_sub ha.2.2 (le_refl (sphericalPower (reference τ)))) (sq_nonneg _)

theorem WaveEstimates.expansions (hw : WaveEstimates)
    (hr : ScatteringExpansion (sphericalPower ∘ reference) muStar AStar b 0 M) :
    Expansion (leastPower sphericalPower) sigmaStar (kappaStar b) (gammaStar b M) ∧
    Expansion (leastPower Angular.power) sigmaStar (kappaStar b) (gammaStar b M) ∧
    Expansion (fun τ => (extendedInfimum τ).toReal) sigmaStar (kappaStar b) (gammaStar b M) :=
  ⟨hr.optimal.transfer hw.relative.1,hr.optimal.transfer hw.relative.2.1,
    hr.optimal.transfer hw.relative.2.2⟩

end HawkingRadiation
