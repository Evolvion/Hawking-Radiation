import HawkingRadiation.TraceComparison
import HawkingRadiation.TransitionPower

/-! # A dimmer spherical emitter must transmit more as well as less -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform
open Transfer

variable {e f : Exterior}

/-- Almost everywhere comparison of spherical probabilities implies
the corresponding luminosity comparison at the same temperature. -/
theorem power_order (ht : e.τ = f.τ)
    (h : ∀ᵐ k ∂volume.restrict (Ioi 0), probability₀ e k ≤ probability₀ f k) :
    sphericalPower e ≤ sphericalPower f := by
  rw [sphericalPower,sphericalPower,luminosity_integral,luminosity_integral]
  refine integral_mono_ae (exteriorSpectrum_integrable e) (exteriorSpectrum_integrable f) ?_
  filter_upwards [h,ae_restrict_mem measurableSet_Ioi] with k hk hp
  have hh : horizonScale e = horizonScale f := by rw [horizonScale,horizonScale,ht]
  rw [probability₀,probability₀,unscale,unscale,hh] at hk
  have hs := horizonScale_pos f
  have hu : 0 < k := hp
  exact mul_le_mul_of_nonneg_right (le_of_mul_le_mul_left hk (by positivity)) (weight_pos hp).le

/-- At fixed temperature the charged probability cannot be reduced
almost everywhere by a different regular exterior. -/
theorem probability_rigidity (he : e.regularOutside)
    (h : ∀ᵐ k ∂volume.restrict (Ioi 0), probability₀ e k ≤ probability₀ (Charged.exterior e.τ) k) :
    ∀ r ≥ 1, e.A r = 1 ∧ e.f r = (1-1/r)*(1-(1-e.τ)/r) := by
  obtain ⟨hl,hu⟩ := charged_log_maximal he
  refine hu.mp (le_antisymm hl ?_)
  refine integral_mono_ae (exterior_log_budget _).1 (exterior_log_budget _).1 ?_
  filter_upwards [h,ae_restrict_mem measurableSet_Ioi] with k hk hp
  exact neg_le_neg (log_le_log (probability₀_mem e hp).1 hk)

/-- Any strict gain in spherical power entails two sets of frequencies
of positive measure with opposite signs in the transmission change. -/
theorem transmission_tradeoff (he : e.regularOutside)
    (h : sphericalPower e < Charged.power e.τ) :
    (∃ᵐ k ∂volume.restrict (Ioi 0), probability₀ e k < probability₀ (Charged.exterior e.τ) k) ∧
    (∃ᵐ k ∂volume.restrict (Ioi 0), probability₀ (Charged.exterior e.τ) k < probability₀ e k) := by
  have ht := Charged.temperature e.temperature
  constructor
  · intro hn
    apply h.not_ge
    refine power_order ht ?_
    filter_upwards [hn] with k hk using le_of_not_gt hk
  intro hn
  have hf := probability_rigidity he (by
    filter_upwards [hn] with k hk using le_of_not_gt hk)
  have heq (r : ℝ) (hr : 1 < r) : 1/e.g r - 1/(Charged.exterior e.τ).g r = 0 := by
    obtain ⟨ha,hg⟩ := hf r hr.le
    rw [Exterior.g,ha,one_mul,hg,Charged.exterior_eq e.temperature,Exterior.g]
    change 1/Layer.RN e.τ r - 1/(1*Layer.RN e.τ r) = 0
    rw [one_mul,sub_self]
  have hw := Response.power_difference ht.symm (le_refl (0:ℝ))
    (fun r hr => by rw [heq r hr,abs_zero,zero_div])
  have hz : sphericalPower e - sphericalPower (Charged.exterior e.τ) = 0 := by
    refine hw.trans (Eq.trans (b := ∫ _ : ℝ in Ioi 1, (0:ℝ)) ?_ (by simp))
    exact setIntegral_congr_fun measurableSet_Ioi (fun r hr => by rw [heq r hr,zero_mul])
  exact h.ne (sub_eq_zero.mp hz)

end HawkingRadiation.Uniform
