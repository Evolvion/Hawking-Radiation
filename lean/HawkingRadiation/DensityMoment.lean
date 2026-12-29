import HawkingRadiation.DensityIntegral

/-! # The borderline reference moment

The core interval contributes exactly one logarithm to the bound.
Outside it, the remaining mass alone controls the integral.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {g : ℝ → ℝ} {s₀ ρ t C : ℝ}

theorem moment_bound (p : Profile s₀ ρ g) (ht : 0 < t) (ha : t ≤ s₀) (hb : s₀ ≤ 1)
    (hc : 0 ≤ C) (hx : ∀ s ≥ s₀, tail g s ≤ C*t/s)
    (hg : ∀ s > s₀, g s ≤ C*t/s^2) :
    moment s₀ g ≤ C^2 * t^2 * (1+log (1/t)) := by
  let f := fun s => weight s*tail g s*g s
  have hp := ht.trans_le ha
  have hi : IntegrableOn f (Ioc s₀ 1) := p.moment_integrable.mono_set Ioc_subset_Ioi_self
  have hj : IntegrableOn f (Ioi 1) := p.moment_integrable.mono_set (Ioi_subset_Ioi hb)
  have hk : IntegrableOn (fun s : ℝ => 1/s) (Ioc s₀ 1) := by
    have hu : ContinuousOn (fun s : ℝ => 1/s) (Icc s₀ 1) :=
      continuousOn_const.div continuousOn_id (fun _ hs => (hp.trans_le hs.1).ne')
    exact hu.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h₁ : (∫ s in Ioc s₀ 1, f s) ≤ ∫ s in Ioc s₀ 1, (C*t)^2*(1/s) := by
    apply setIntegral_mono_on hi (hk.const_mul _) measurableSet_Ioc
    intro s hs
    have hs' := hs.1
    have hu := hp.trans hs'
    have h₁ := mul_le_mul (show weight s ≤ s^2 from min_le_right _ _) (hx s hs'.le)
      (p.range hs'.le).1 (sq_nonneg _)
    have h₂ := mul_le_mul h₁ (hg s hs') (p.nonneg s hs') (by positivity)
    exact h₂.trans_eq (by field_simp)
  have h₂ : (∫ s in Ioi 1, f s) ≤ ∫ s in Ioi 1, C*t*g s := by
    apply setIntegral_mono_on hj ((p.restrict hb).const_mul _) measurableSet_Ioi
    intro s hs
    have hu := hb.trans_lt (show 1 < s from hs)
    have h₀ : tail g s ≤ C*t := (hx s hu.le).trans (div_le_self (by positivity) (le_of_lt hs))
    exact mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_left (p.range hu.le).1 (weight_le _)).trans h₀) (p.nonneg _ hu)
  rw [integral_const_mul,← intervalIntegral.integral_of_le (f := fun s => 1/s) hb,integral_one_div_of_pos hp
    zero_lt_one] at h₁
  rw [integral_const_mul] at h₂
  have hm := hx 1 hb
  rw [div_one] at hm
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ C*t))
  have hl := log_le_log (one_div_pos.mpr hp) (one_div_le_one_div_of_le ht ha)
  change (∫ s in Ioi s₀, f s) ≤ _
  rw [← Ioc_union_Ioi_eq_Ioi hb,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hi hj]
  linarith only [h₁,h₃,mul_le_mul_of_nonneg_left hl (sq_nonneg (C*t))]

end HawkingRadiation.Density
