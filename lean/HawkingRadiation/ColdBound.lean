import HawkingRadiation.ShortFlight
import HawkingRadiation.FlightMatch
import HawkingRadiation.SpectralRigidity

/-! # The lower bound without a supplied throat limit

A putative violation has bounded upper slope along a subsequence.
The phase estimate forces short optical flight, providing a second
subsequence with a matched inner radius. Comparison then excludes
the violation. The proof applies to the full power by positivity.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {e : ℕ → Exterior} {t ρ : ℕ → ℝ} {D E N Ns : ℕ → ℝ → ℝ} {μ K : ℝ}

namespace Outer

variable (o : Outer e t ρ D N Ns μ)

include o

theorem extract (h : ∀ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ K) :
    ∃ (φ : ℕ → ℕ) (A : ℝ) (d : ℕ → ℝ) (R : ℕ → ℝ → ℝ),
      StrictMono φ ∧ Comparison (e ∘ φ) (t ∘ φ) d (ρ ∘ φ) R
        (D ∘ φ) (N ∘ φ) (Ns ∘ φ) A μ := by
  obtain ⟨φ,A,d,R,hφ,_,hm,hf⟩ :=
    Throat.exists_subseq_match_flight o.scale (by norm_num : (1:ℝ) < 2)
      (o.large.eventually (eventually_ge_atTop _)) (fun _ hx => o.short h hx.1)
  have p := o.subseq hφ.tendsto_atTop
  exact ⟨φ,A,d,R,hφ, ⟨p.cold,p.large,p.model.small,hm,hf,p.flat,p.floor⟩,
    p.waves,p.model,p.order,p.tail⟩

theorem first_order : Lower (slope e (luminosity ∘ D)) sigmaStar := by
  intro x hx
  by_contra hn
  have hf : ∃ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ x := by
    intro h
    exact hn (h.mono fun _ h' => lt_of_not_ge h')
  obtain ⟨φ,hφ,hp⟩ := extraction_of_frequently_atTop hf
  obtain ⟨ψ,A,d,R,hψ,c⟩ := (o.subseq hφ.tendsto_atTop).extract (K := x)
    (Eventually.of_forall hp)
  obtain ⟨n,hn⟩ := (c.first_order x hx).exists
  exact hn.not_ge (hp (ψ n))

theorem total_lower {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n) :
    Lower (slope e P) sigmaStar := by
  apply o.first_order.mono
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem spherical_limit {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n)
    (he : Tendsto (slope e P) atTop (𝓝 sigmaStar)) :
    Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar) := by
  apply o.first_order.squeeze he
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem mass_and_lapse (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    μ = muStar ∧ ∃ (φ : ℕ → ℕ) (d : ℕ → ℝ) (R : ℕ → ℝ → ℝ),
      StrictMono φ ∧ Comparison (e ∘ φ) (t ∘ φ) d (ρ ∘ φ) R
        (D ∘ φ) (N ∘ φ) (Ns ∘ φ) AStar muStar := by
  obtain ⟨φ,A,d,R,hφ,c⟩ := o.extract
    ((he.eventually_lt_const (show sigmaStar < sigmaStar+1 by linarith)).mono fun _ h => h.le)
  obtain ⟨hμ,hA⟩ := c.equality (P := luminosity ∘ D ∘ φ)
    (Eventually.of_forall fun _ => le_rfl) (he.comp hφ.tendsto_atTop)
  exact ⟨hμ,φ,d,R,hφ,hA ▸ hμ ▸ c⟩

end Outer
end HawkingRadiation
