import HawkingRadiation.LeadingTiny
import HawkingRadiation.TinyDiagonal

/-!
# Canonical exterior data for the comparison at a fixed outer slab

For every sufficiently small fixed cut and sufficiently late member
of the sequence the splitting holds. Auxiliary model values beyond
this range are immaterial.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.TinyWall

open Transfer Leading Heat.Slab
open HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {J : ℕ → ℕ} {B θ : ℝ} (h : TinyWall e (horizonScale ∘ e) J)

theorem comparison (hB : 0 < B) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hs : ∀ᶠ n in atTop, ∀ r ∈ Icc B (2*B),
      1+θ ≤ (thermal (e n) (horizonScale (e n)) r)⁻¹) :
    ∃ S M : ℕ → ℕ → ℝ → ℝ,
      (∀ᶠ j in atTop, ∀ᶠ n in atTop, Split (dyad (J n)) (dyad j) B θ
        (tinyPhi e (horizonScale ∘ e) J n) (h.sampleG n) (S j n) (M j n)) ∧
      ∀ x, 0 < x → ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, |S j n x - M j n x| ≤ ε := by
  let v := fun n => inverse (thermal (e n) (horizonScale (e n)))
  let P := fun j n (m : ℝ → ℝ) =>
    Split (dyad (J n)) (dyad j) B θ (phi (dyad (J n)) (v n)) (h.sampleG n)
      (joined (dyad (J n)) (dyad j) (v n) m) m
  have he : ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∃ m, P j n m := by
    filter_upwards [dyad_limit.eventually_lt_const (half_pos hB)] with j hj
    filter_upwards [h.large.eventually (eventually_ge_atTop j),hs] with n hn hn'
    have h₀ := (h.spectral_data n).optical_ge
    apply Leading.split (dyad_pos _) (dyad_anti hn) hB hj.le hθ
      (h.spectral_data n).optical_continuous h₀ _ (h.sample_true n)
    intro r hr
    by_cases hI : r ∈ Icc B (2*B)
    · exact (add_le_add_right (mul_le_of_le_one_right hθ.1 (bump_bounds B r).2) 1).trans
        (hn' r hI)
    rw [trial,changeSpeed,bump_zero hB hI,mul_zero,add_zero]
    exact h₀ r ((dyad_anti hn).trans hr)
  have hc (j n : ℕ) : ∃ m, (∃ m, P j n m) → P j n m := by
    by_cases hm : ∃ m, P j n m
    · exact ⟨_,fun _ => hm.choose_spec⟩
    exact ⟨0,fun h => (hm h).elim⟩
  choose M hM using hc
  let S := fun j n => joined (dyad (J n)) (dyad j) (v n) (M j n)
  have hp : ∀ᶠ j in atTop, ∀ᶠ n in atTop, P j n (M j n) :=
    he.mono fun j hj => hj.mono fun n hn => hM j n hn
  refine ⟨S,M,hp,?_⟩
  intro x hx ε hε
  filter_upwards [hp,tiny_correction h hB hθ.2 hx hε] with j hj hj'
  filter_upwards [hj,hj'] with n hn hn'
  exact hn' hn

theorem free_comparison (hB : 0 < B) :
    ∃ S M : ℕ → ℕ → ℝ → ℝ,
      (∀ᶠ j in atTop, ∀ᶠ n in atTop, Split (dyad (J n)) (dyad j) B 0
        (tinyPhi e (horizonScale ∘ e) J n) (h.sampleG n) (S j n) (M j n)) ∧
      ∀ x, 0 < x → ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop, |S j n x - M j n x| ≤ ε := by
  apply h.comparison hB ⟨le_rfl,zero_le_one⟩
  filter_upwards [h.radius.eventually_lt_const hB] with n hn r hr
  rw [add_zero]
  exact (h.spectral_data n).optical_ge r (hn.le.trans hr.1)

end HawkingRadiation.TinyWall
