import HawkingRadiation.MatchedAngular
import HawkingRadiation.MatchedJoin

/-! # Uniform logarithmic expansion for arbitrary fixed matching radii -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

open Asymptotics

/-- All three constants are independent of the interior matter profile,
the charge deficit and the exterior mass. -/
theorem uniform_bounds (α β b : ℝ) (ha : 0 < α) (hβ : 0 < β) (hb : 4 ≤ b) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (e : Exterior) (δ μ : ℝ), Profile e α β b δ μ → e.τ ≤ ε →
      |sphericalPower e-approximation e δ μ| ≤ K*e.τ^2 ∧
      |Angular.power e-approximation e δ μ| ≤ K*e.τ^2 ∧
      0 ≤ Angular.power e-sphericalPower e ∧
      Angular.power e-sphericalPower e ≤ K*e.τ^4 := by
  let c := sphericalError b (scale α β b) (denominatorError α β b)
  let d := Angular.factor*Barrier.constant α β b*Angular.budget
  have hc : 0 < cut b := by unfold cut; linarith
  have hp := coreScale_pos ha hβ
  refine ⟨min (4*π*coreScale α β) (4*π/cut b),by positivity,|c|+|d|+1,by positivity,?_⟩
  intro e δ μ h ht
  have hτ := e.temperature
  have ht' : horizonScale e ≤ coreScale α β :=
    (div_le_iff₀' (by positivity : 0 < 4*π)).mpr (ht.trans (min_le_left _ _))
  have hu : horizonScale e*cut b ≤ 1 := by
    have hh := (le_div_iff₀ hc).mp (ht.trans (min_le_right _ _))
    rw [horizonScale,div_mul_eq_mul_div,div_le_one (by positivity)]
    exact hh
  have hs : |sphericalPower e-approximation e δ μ| ≤ |c| * e.τ^2 :=
    (h.spherical ht' hu).trans (mul_le_mul_of_nonneg_right (le_abs_self c) (sq_nonneg _))
  have h₀ : 0 ≤ Angular.power e-sphericalPower e := Angular.power_nonneg _
  have h₁ : Angular.power e-sphericalPower e ≤ |d| * e.τ^4 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self d) (by positivity))
    exact h.angular_quartic.trans_eq (by unfold d; ring)
  have he := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hτ.1.le hτ.2 (by decide : (2:ℕ) ≤ 4)) (abs_nonneg d)
  refine ⟨hs.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg d]) (sq_nonneg _)),
    ?_,h₀,h₁.trans (mul_le_mul_of_nonneg_right (by linarith [abs_nonneg c]) (by positivity))⟩
  refine (abs_sub_le _ (sphericalPower e) _).trans ?_
  rw [abs_of_nonneg h₀]
  linarith only [hs,h₁,he,sq_nonneg e.τ]

/-- The mass, lapse and offset are evaluated on each exterior at its
actual temperature. No convergence of any of these parameters is needed. -/
theorem cold_expansion {ι : Type*} {l : Filter ι} {e : ι → Exterior} {δ μ : ι → ℝ}
    (ha : 0 < α) (hβ : 0 < β) (hb : 4 ≤ b)
    (hh : ∀ᶠ i in l, Profile (e i) α β b (δ i) (μ i))
    (ht : Tendsto (fun i => (e i).τ) l (𝓝 0)) :
    (fun i => sphericalPower (e i)-approximation (e i) (δ i) (μ i)) =O[l]
      (fun i => (e i).τ^2) ∧
    (fun i => Angular.power (e i)-approximation (e i) (δ i) (μ i)) =O[l]
      (fun i => (e i).τ^2) ∧
    (fun i => Angular.power (e i)-sphericalPower (e i)) =O[l] (fun i => (e i).τ^4) := by
  obtain ⟨ε,hε,K,_,h⟩ := uniform_bounds α β b ha hβ hb
  refine ⟨isBigO_iff.mpr ⟨K,?_⟩,isBigO_iff.mpr ⟨K,?_⟩,
    angular_isBigO (hh.mono fun _ hi => ⟨_,_,hi⟩)⟩ <;>
      filter_upwards [hh,ht.eventually_lt_const hε] with i hi hu <;>
      rw [Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg _)]
  · exact (h _ _ _ hi hu.le).1
  exact (h _ _ _ hi hu.le).2.1

end HawkingRadiation.Matched
