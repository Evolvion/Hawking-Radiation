import HawkingRadiation.ThermalBound
import HawkingRadiation.SecondOrder
import HawkingRadiation.EndpointRigidity
import HawkingRadiation.Visible
import HawkingRadiation.SpectralRigidity

/-! # Equality for the entire cold sequence

Re-select a comparison wall on each subsequence. The strict heat gain
on a slab forces convergence of the mass at every thermal radius. This
removes the auxiliary one-sided exterior error from the spectral limit.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

theorem limit_of_refinements {f : ℕ → ℝ} {a : ℝ}
    (h : ∀ φ : ℕ → ℕ, StrictMono φ → ∃ ψ : ℕ → ℕ,
      Tendsto (f ∘ φ ∘ ψ) atTop (𝓝 a)) : Tendsto f atTop (𝓝 a) := by
  intro s hs
  by_contra hn
  have hf : ∃ᶠ n in atTop, f n ∉ s := by
    intro he
    exact hn (he.mono fun _ h' => not_not.mp h')
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ,hψ⟩ := h φ hφ
  obtain ⟨n,hn⟩ := (hψ.eventually (show ∀ᶠ x in 𝓝 a, x ∈ s from hs)).exists
  exact hp (ψ n) hn

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {D E : ℕ → ℝ → ℝ}

namespace ThermalSequence

variable (s : ThermalSequence e t D)
  (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar))

include s he

theorem refined :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ CoreLimit (e ∘ φ) (t ∘ φ) ∧
      VisibleMass (e ∘ φ) (t ∘ φ) muStar ∧
      Spectrum.SpectralLimit (fun n => (e (φ n)).τ) (D ∘ φ) muStar AStar := by
  obtain ⟨φ,B,ρ,N,Ns,hφ,c⟩ := s.select
  have hK := (he.eventually_lt_const
    (show sigmaStar < sigmaStar+1 by linarith)).mono fun _ h => h.le
  obtain ⟨μ,ψ,hψ,hm⟩ := c.mass_limit (K := sigmaStar+1) (hφ.tendsto_atTop.eventually hK)
  have w := c.subseq hψ.tendsto_atTop
  have o := w.outer hm
  obtain ⟨_,ξ,d,R,hξ,m⟩ := o.mass_and_lapse (he.comp (hφ.comp hψ).tendsto_atTop)
  have hh := he.comp (hφ.comp (hψ.comp hξ)).tendsto_atTop
  have hv := m.visible_of_equality hh
    (Eventually.of_forall fun n => ⟨(w.data (ξ n)).actual,(w.data (ξ n)).model⟩)
  exact ⟨φ ∘ ψ ∘ ξ,hφ.comp (hψ.comp hξ),
    ⟨m.scales.cold,m.scales.orbit.scale,m.moving_lapse hh,m.fixed_lapse hh⟩,hv,
    m.spectrum hh (m.exterior_negligible hv)⟩

theorem core : CoreLimit e t := by
  refine ⟨s.cold,fun n => (s.radiation n).scale,?_,?_⟩
  · apply limit_of_refinements
    intro φ hφ
    obtain ⟨ψ,_,hc,_⟩ := (s.subseq hφ.tendsto_atTop).refined (he.comp hφ.tendsto_atTop)
    exact ⟨ψ,hc.moving⟩
  · apply limit_of_refinements
    intro φ hφ
    obtain ⟨ψ,_,hc,_⟩ := (s.subseq hφ.tendsto_atTop).refined (he.comp hφ.tendsto_atTop)
    exact ⟨ψ,hc.fixed⟩

theorem visible : VisibleMass e t muStar := by
  intro B hB
  apply limit_of_refinements
  intro φ hφ
  obtain ⟨ψ,_,_,hv,_⟩ := (s.subseq hφ.tendsto_atTop).refined (he.comp hφ.tendsto_atTop)
  exact ⟨ψ,hv B hB⟩

theorem spectrum (hn : ∀ n k, 0 < k → 0 ≤ D n k) :
    Spectrum.SpectralLimit (fun n => (e n).τ) D muStar AStar := by
  have ht := cold_scale s.cold (fun n => (s.radiation n).scale)
  refine ⟨fun n => (e n).temperature.1, tendsto_nhdsWithin_iff.mp ht |>.1,
    hn,fun n => (s.radiation n).sphere.raw,?_⟩
  apply limit_of_refinements
  intro φ hφ
  obtain ⟨ψ,_,_,_,hl⟩ := (s.subseq hφ.tendsto_atTop).refined (he.comp hφ.tendsto_atTop)
  exact ⟨ψ,hl.l1⟩

end ThermalSequence
end HawkingRadiation
