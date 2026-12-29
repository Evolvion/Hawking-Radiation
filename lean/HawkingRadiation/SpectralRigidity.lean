import HawkingRadiation.Saturation

/-! # Weighted spectral rigidity at the sharp slope

The extra exterior input is one-sided. The integral of the negative
part of the difference of the two reflecting densities must be o(t).
Equality of their signed costs then forces strong convergence.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support Transfer

structure Vanishing (F : ℕ → ℝ → ℝ) : Prop where
  integrable : ∀ n, IntegrableOn (F n) (Ioi 0)
  small : Tendsto (fun n => ∫ k in Ioi 0, |F n k|) atTop (𝓝 0)

namespace Vanishing

variable {F G : ℕ → ℝ → ℝ}

theorem add (h : Vanishing F) (h' : Vanishing G) :
    Vanishing (fun n k => F n k + G n k) := by
  refine ⟨fun n => (h.integrable n).add (h'.integrable n), ?_⟩
  have hh := h.small.add h'.small
  rw [zero_add] at hh
  refine tendsto_const_nhds.squeeze' hh
    (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards with n
  rw [← integral_add (h.integrable n).abs (h'.integrable n).abs]
  exact integral_mono ((h.integrable n).add (h'.integrable n)).abs
    ((h.integrable n).abs.add (h'.integrable n).abs) fun _ => abs_add_le _ _

theorem of_signed (hi : ∀ n, IntegrableOn (F n) (Ioi 0))
    (h : Tendsto (fun n => ∫ k in Ioi 0, F n k) atTop (𝓝 0))
    (hn : Tendsto (fun n => ∫ k in Ioi 0, max (-F n k) 0) atTop (𝓝 0)) :
    Vanishing F := by
  refine ⟨hi, ?_⟩
  have hh := h.add (hn.const_mul 2)
  rw [mul_zero, zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  have hi' : IntegrableOn (fun k => max (-F n k) 0) (Ioi 0) :=
    (hi n).neg.sup (integrable_zero _ _ _)
  rw [← integral_const_mul, ← integral_add (hi n) (hi'.const_mul 2)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  dsimp only
  rcases le_total 0 (F n k) with hm | hm
  · rw [max_eq_right (neg_nonpos.mpr hm), abs_of_nonneg hm]
    ring
  · rw [max_eq_left (neg_nonneg.mpr hm), abs_of_nonpos hm]
    ring

end Vanishing

theorem FinitePower.raw {D : ℝ → ℝ} (h : FinitePower D) :
    IntegrableOn (fun k => D k * Spectrum.p k) (Ioi 0) := by
  have he : (fun k => D k * Spectrum.p k) =
      fun k => (π^4 / 15) * (D k * weight k) := by
    funext k
    unfold weight
    field_simp
  rw [he]
  exact Integrable.const_mul h _

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D E N Ns R : ℕ → ℝ → ℝ} {A μ : ℝ}

namespace Comparison

variable (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem nonneg (n : ℕ) {k : ℝ} (hk : 0 < k) : 0 ≤ D n k := by
  obtain ⟨P,Q,_,_,_,_,hd,_⟩ := c.waves.data n k hk
  rw [hd, P.D_eq Q (c.scales.positive n) hk]
  exact div_nonneg zero_le_one (Complex.normSq_nonneg _)

theorem model_rigidity :
    Vanishing (fun n k => ((Ns n k - 1)/t n - μ*(π*k))*weight k) := by
  constructor
  · intro n
    have hu : (fun k => ((Ns n k - 1)/t n - μ*(π*k))*weight k) =
        fun k => (Ns n k-1)/t n*weight k - μ*π*(k^1 * weight k) := by
      funext k
      ring
    rw [hu]
    exact (c.model.correction_integrable n).sub ((weight_moment 1).const_mul _)
  · apply c.model.weighted_L1.congr'
    filter_upwards with n
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk
    dsimp only
    rw [abs_mul, abs_of_pos (weight_pos hk)]

theorem exterior_rigidity (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar))
    (hn : Negligible t N Ns) :
    Vanishing (fun n => increment (t n) (N n) (Ns n)) := by
  refine Vanishing.of_signed
    (fun n => increment_integrable (c.waves.wall n) (c.model.integrable n) _) ?_ hn
  apply (c.wall_saturation he).congr'
  filter_upwards with n
  exact (increment_integral (c.waves.wall n) (c.model.integrable n) _).symm


theorem spectrum (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar))
    (hn : Negligible t N Ns) :
    Spectrum.SpectralLimit (fun n => (e n).τ) D μ A := by
  refine ⟨fun n => (e n).temperature.1, c.scales.temperature,
    fun n _ hk => c.nonneg n hk, fun n => (c.waves.sphere n).raw, ?_⟩
  have hf : IntegrableOn (fun k => Throat.loss k/A * weight k) (Ioi 0) := by
    simp_rw [div_mul_eq_mul_div]
    exact Throat.loss_weight_integrable.div_const _
  have hv : Vanishing (fun n k =>
      increment (t n) (D n) (N n) k - Throat.loss k/A * weight k) :=
    ⟨fun n => (increment_integrable (c.waves.sphere n) (c.waves.wall n) _).sub hf,
      c.throat_rigidity he⟩
  let C := (π^4/15)/(4*π)
  have hc : 0 < C := by unfold C; positivity
  have hu := ((hv.add (c.exterior_rigidity he hn)).add c.model_rigidity).small.const_mul C
  rw [mul_zero] at hu
  apply hu.congr'
  filter_upwards with n
  rw [← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k hk
  dsimp only
  rw [← abs_of_pos hc, ← abs_mul, Throat.loss_eq hk, c.scales.orbit.scale]
  congr 1
  unfold C increment weight Spectrum.correction
  have ht := c.scales.positive n
  have ha : 0 < A := by
    rw [(c.equality (Eventually.of_forall fun _ => le_rfl) he).2]
    exact AStar_pos
  field_simp
  ring

/-- The full spectrum inherits the same weighted limit from nonnegative
higher modes and equality of the total slope. -/
theorem total_spectrum (hle : ∀ n k, 0 < k → D n k ≤ E n k)
    (hi : ∀ n, FinitePower (E n))
    (he : Tendsto (slope e (luminosity ∘ E)) atTop (𝓝 sigmaStar)) (hn : Negligible t N Ns) :
    Spectrum.SpectralLimit (fun n => (e n).τ) E muStar AStar := by
  have hp : ∀ᶠ n in atTop, luminosity (D n) ≤ luminosity (E n) := by
    filter_upwards with n
    rw [luminosity_integral, luminosity_integral]
    apply integral_mono_ae (c.waves.sphere n) (hi n)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact mul_le_mul_of_nonneg_right (hle n k hk) (weight_pos hk).le
  have hs := c.spectrum (c.spherical_limit hp he) hn
  obtain ⟨hm,ha⟩ := c.equality hp he
  rw [hm,ha] at hs
  refine hs.of_larger hle (fun n => (hi n).raw) ?_
  rw [slope_eq_cost]
  apply (he.mul_const Spectrum.mass).congr'
  filter_upwards with n
  have hτ := (e n).temperature.1
  have hm' := Spectrum.mass_pos
  rw [slope, Function.comp_apply, luminosity]
  field_simp

end Comparison
end HawkingRadiation
