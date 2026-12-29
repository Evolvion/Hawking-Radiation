import HawkingRadiation.ReferenceWaveIntegrated
import HawkingRadiation.CoefficientTable
import HawkingRadiation.ThinPrice
import HawkingRadiation.ThinMatched

/-! # Limiting spherical and total luminosities of the five-radius family -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Thin

open Layer

open HawkingRadiation.Uniform

theorem spherical :
    Tendsto (fun τ => (sphericalPower (exterior τ)-1)/τ)
      (𝓝[>] (0:ℝ)) (𝓝 coefficient) := by
  apply tendsto_iff_seq_tendsto.mpr
  intro τ ht
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually ready)
  let e (n : ℕ) := exterior (τ (n+j))
  have hs (n : ℕ) : (e n).τ = τ (n+j) := (hj _ (Nat.le_add_left _ _)).1
  have hx := ht.comp (tendsto_add_atTop_nat j)
  have hp : Tendsto (fun n => horizonScale (e n)) atTop (𝓝 0) := by
    have hu := (tendsto_nhdsWithin_iff.mp hx).1.div_const (4*π)
    rw [zero_div] at hu
    apply hu.congr'
    filter_upwards with n
    rw [horizonScale,hs]
    rfl
  have h (n : ℕ) : ReferenceWave.Profile (e n) (horizonScale (e n)) (alpha/2)
      (delta (τ (n+j))) (outsideMass (τ (n+j))) := (hj _ (Nat.le_add_left _ _)).2
  have he := ReferenceWave.matched h hp (lapse_limit.comp hx) alpha_pos (mass_limit.comp hx)
    (fun n => exteriorSpectrum_physical (e n))
  apply (tendsto_add_atTop_iff_nat j).mp
  refine he.1.congr' ?_
  filter_upwards with n
  rw [hs]
  rfl

theorem higher :
    Tendsto (fun τ => (Angular.power (exterior τ)-sphericalPower (exterior τ))/τ)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have h := ((ht.pow 3).const_mul (Angular.factor*Angular.constant (alpha/2))).mul_const
    Angular.budget
  rw [zero_pow (by decide : (3:ℕ) ≠ 0),mul_zero,zero_mul] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact div_nonneg (Angular.power_nonneg _) (show 0 < τ from hτ).le
  filter_upwards [matching,selected,self_mem_nhdsWithin] with τ hm he hτ
  have hu := ((Angular.physical _).bound hm).power (Angular.constant_nonneg _)
  rw [he.2] at hu
  rw [Angular.power,Angular.totalP,sphericalPower,add_sub_cancel_left,
    div_le_iff₀ (show 0 < τ from hτ)]
  exact hu.trans_eq (by ring)

theorem total : Tendsto (fun τ => (Angular.power (exterior τ)-1)/τ)
    (𝓝[>] (0:ℝ)) (𝓝 coefficient) := by
  have hh := spherical.add higher
  rw [add_zero] at hh
  exact hh.congr fun τ => by ring

/-- The gap to the exact optimum, and strict separation from the charged slope. -/
theorem gap : 0 < coefficient - sigmaStar ∧ coefficient - sigmaStar < 0.00017 ∧
    coefficient < 3 := by
  obtain ⟨hl,hu⟩ := coefficient_interval
  obtain ⟨ha,hb⟩ := sigmaStar_interval
  exact ⟨by linarith, by linarith, by linarith⟩

theorem below_charged : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    (exterior τ).τ = τ ∧ Layer.Smooth (exterior τ) ∧
    sphericalPower (exterior τ) < sphericalPower (Charged.exterior τ) ∧
    Angular.power (exterior τ) < Angular.power (Charged.exterior τ) := by
  have h₀ := spherical.eventually_lt charged_spherical_expansion.linear gap.2.2
  have h₁ := total.eventually_lt charged_total_expansion.linear gap.2.2
  filter_upwards [selected,h₀,h₁,self_mem_nhdsWithin] with τ he h k hτ
  have ht : 0 < τ := hτ
  exact ⟨he.2,smooth τ,(sub_lt_sub_iff_right (1:ℝ)).mp ((div_lt_div_iff_of_pos_right ht).mp h),
    (sub_lt_sub_iff_right (1:ℝ)).mp ((div_lt_div_iff_of_pos_right ht).mp k)⟩

end HawkingRadiation.Thin
