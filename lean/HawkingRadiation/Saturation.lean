import HawkingRadiation.FirstOrder

/-! # Equality in the two first-order costs

The first-order slack cannot move between the throat, the exterior
and the higher modes. Each contribution must saturate separately.
The signed Fatou equality theorem then recovers the transmitted
correction relative to the true wall in weighted L¹.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support

theorem Lower.squeeze {f g : ℕ → ℝ} {a : ℝ} (hf : Lower f a)
    (hg : Tendsto g atTop (𝓝 a)) (hle : f ≤ᶠ[atTop] g) : Tendsto f atTop (𝓝 a) := by
  apply tendsto_order.mpr
  refine ⟨hf, fun b hb => ?_⟩
  filter_upwards [hle, hg.eventually_lt_const hb] with n hn hn' using hn.trans_lt hn'

theorem Lower.saturate {f g : ℕ → ℝ} {a b : ℝ} (hf : Lower f a) (hg : Lower g b)
    (hs : Tendsto (fun n => f n + g n) atTop (𝓝 (a+b))) : Tendsto f atTop (𝓝 a) := by
  apply tendsto_order.mpr
  refine ⟨hf, fun y hy => ?_⟩
  let d := (y-a)/2
  filter_upwards [hg (b-d) (by unfold d; linarith),
    hs.eventually_lt_const (show a+b < a+b+d by unfold d; linarith)] with n hn hn'
  unfold d at hn hn'
  linarith

namespace Comparison

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A μ : ℝ}
    (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem spherical_limit {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n)
    (he : Tendsto (slope e P) atTop (𝓝 sigmaStar)) :
    Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar) := by
  apply c.first_order.squeeze he
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem split_costs (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => (luminosity (N n)-1)/t n) atTop (𝓝 (seriesMoment*μ)) ∧
    Tendsto (fun n => (luminosity (D n) - luminosity (N n))/t n)
      atTop (𝓝 ((12*π - 2*seriesMoment)/A)) := by
  obtain ⟨hμ,hA⟩ := c.equality (Eventually.of_forall fun _ => le_rfl) he
  have ht := he.mul_const (4*π)
  have hc : sigmaStar * (4*π) = cost seriesMoment μ A := by
    rw [hμ,hA,sigmaStar, div_mul_cancel₀ _ (by positivity)]
  rw [hc, cost] at ht
  have hu : Tendsto (fun n => (luminosity (N n)-1)/t n +
      (luminosity (D n) - luminosity (N n))/t n) atTop
      (𝓝 (seriesMoment*μ + (12*π - 2*seriesMoment)/A)) := by
    apply ht.congr'
    filter_upwards with n
    have hp := c.scales.positive n
    rw [slope, Function.comp_apply, c.scales.orbit.scale]
    field_simp
    ring
  have ha := c.scales.throat_floor c.waves c.tail (hA ▸ AStar_pos : 0 < A) le_rfl
  exact ⟨c.wall_cost.saturate ha hu, ha.saturate c.wall_cost (by
    simp_rw [add_comm ((luminosity (D _) - luminosity (N _))/_), add_comm ((12*π-2*seriesMoment)/A)]
    exact hu)⟩

theorem wall_saturation (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => (luminosity (N n) - luminosity (Ns n))/t n) atTop (𝓝 0) := by
  have h := (c.split_costs he).1.sub c.model_cost
  rw [sub_self] at h
  apply h.congr'
  filter_upwards with n
  ring

theorem throat_rigidity (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => ∫ k in Ioi 0,
      |increment (t n) (D n) (N n) k - Throat.loss k/A * weight k|) atTop (𝓝 0) := by
  have hA := (c.equality (Eventually.of_forall fun _ => le_rfl) he).2
  have ha : 0 < A := by rw [hA]; exact AStar_pos
  have hf : IntegrableOn (fun k => Throat.loss k/A * weight k) (Ioi 0) := by
    simp_rw [div_mul_eq_mul_div]
    exact Throat.loss_weight_integrable.div_const _
  refine Lower.integral_rigidity hf
    (fun n => increment_integrable (c.waves.sphere n) (c.waves.wall n) (t n)) c.tail ?_ ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact (c.scales.increment_floor c.waves hk ha le_rfl).mul_nonneg (weight_pos hk).le
  · simp_rw [increment_integral (c.waves.sphere _) (c.waves.wall _), Throat.weighted_loss]
    exact (c.split_costs he).2

end Comparison
end HawkingRadiation
