import HawkingRadiation.HeatProduct

/-! # From Gaussian integral order to Planck order

The signed spectral difference is integrable after every positive heat
damping. The Planck multiplier preserves its damped integral inequalities.
Only the final removal of damping uses Planck integrability.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

variable {f : ℝ → ℝ} {a : ℝ}

theorem Positive.const_mul (hf : Positive f) (ha : 0 ≤ a) :
    Positive (fun k => a * f k) := by
  intro u hu
  obtain ⟨hi,h⟩ := hf u hu
  simp_rw [mul_assoc]
  refine ⟨hi.integrable.const_mul a, ?_⟩
  rw [integral_const_mul]
  exact mul_nonneg ha h

/-- Removal of the last damping when the undamped function is integrable. -/
theorem Positive.undamped (hf : Positive f) (hi : IntegrableOn f (Ioi 0)) :
    0 ≤ ∫ k in Ioi 0, f k := by
  let u := fun n : ℕ => 1/(n+1:ℝ)
  have hu (n : ℕ) : 0 < u n := by unfold u; positivity
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let F := fun n k => f k * exp (-u n*k^2)
  have hF (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) :=
    (hf _ (hu n)).1.integrable.aestronglyMeasurable
  have hB (n : ℕ) : ∀ᵐ k ∂volume.restrict (Ioi (0:ℝ)), ‖F n k‖ ≤ ‖f k‖ := by
    refine Eventually.of_forall fun k => ?_
    unfold F
    rw [norm_mul, norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hu n).le)
        (sq_nonneg _)))
  have hL : ∀ᵐ k ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => F n k) atTop (𝓝 (f k)) := by
    refine Eventually.of_forall fun k => ?_
    simpa [F,Function.comp_def] using (((continuous_exp.tendsto _).comp
      (ht.neg.mul_const (k^2))).const_mul (f k))
  exact ge_of_tendsto
    (tendsto_integral_of_dominated_convergence _ hF hi.integrable.norm hB hL)
    (Eventually.of_forall fun n => (hf _ (hu n)).2)

/-- The heat hypothesis is linear, so no sign assumption on the individual
spectra or measurability beyond that in the integrability hypotheses is needed. -/
theorem planck_order {N₁ N₂ : ℝ → ℝ}
    (hp₁ : IntegrableOn (fun k => N₁ k * weight k) (Ioi 0))
    (hp₂ : IntegrableOn (fun k => N₂ k * weight k) (Ioi 0))
    (hi₁ : ∀ u : ℝ, 0 < u → IntegrableOn (fun k => N₁ k * k^2 * exp (-u*k^2)) (Ioi 0))
    (hi₂ : ∀ u : ℝ, 0 < u → IntegrableOn (fun k => N₂ k * k^2 * exp (-u*k^2)) (Ioi 0))
    (hle : ∀ u : ℝ, 0 < u → (∫ k in Ioi 0, N₁ k * k^2 * exp (-u*k^2)) ≤
      ∫ k in Ioi 0, N₂ k * k^2 * exp (-u*k^2)) :
    (∫ k in Ioi 0, N₁ k * weight k) ≤ ∫ k in Ioi 0, N₂ k * weight k := by
  have hf : Positive (fun k => N₂ k * k^2 - N₁ k * k^2) := by
    intro u hu
    have h₁ := (hi₁ u hu).integrable
    have h₂ := (hi₂ u hu).integrable
    simp_rw [sub_mul]
    refine ⟨h₂.sub h₁, ?_⟩
    rw [integral_sub h₂ h₁]
    exact sub_nonneg.mpr (hle u hu)
  have hg : Positive (fun k => N₂ k * weight k - N₁ k * weight k) := by
    have he (k : ℝ) : N₂ k * weight k - N₁ k * weight k =
        (15/π^4) * ((N₂ k*k^2 - N₁ k*k^2) * planck k) := by
      unfold weight Spectrum.p planck
      ring
    simp_rw [he]
    exact (Multiplier.planck.preserve hf).const_mul (by positivity)
  have h := hg.undamped (hp₂.integrable.sub hp₁.integrable)
  rw [integral_sub hp₂.integrable hp₁.integrable] at h
  exact sub_nonneg.mp h

end HawkingRadiation.Heat
