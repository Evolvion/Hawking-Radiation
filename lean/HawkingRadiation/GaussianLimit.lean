import HawkingRadiation.GaussianReverse
import HawkingRadiation.HotFlow

/-! Limit passage from ordered finite segments to the luminosity criterion.
The cost bound is required only on the faster comparison profiles. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

private def capped (B : ℝ) (G : ℝ → ℝ) (k : ℝ) := G k / (4*B^2*k^2)

private lemma capped_weight {B k : ℝ} (hb : 0 < B) (hk : 0 < k) (G : ℝ → ℝ) :
    capped B G k * weight k = f₀ k * G k / (4*B^2*(π^4/15)) := by
  unfold capped weight Spectrum.p f₀
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  field_simp

private lemma capped_integrable {B : ℝ} (hb : 0 < B)
    {A : ℂ → ℂ} (ha : BoundedAmplitude A) :
    IntegrableOn (fun k => capped B (probability A) k * weight k) (Ioi 0) := by
  refine ((integrable_transmission ha.measurable_probability (fun k _ => ha.probability_range k)).div_const
     (4*B^2*(π^4/15))).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact (capped_weight hb hk _).symm

/-- Gaussian test for a limit of ordered finite lead transmissions. Neither
convergence of the slower costs nor domination of their logarithms is needed.
All lengths and frequencies are those of the original radial equation. -/
theorem gaussian_limit {s B τ C : ℝ} {a b : ℕ → ℝ} {G D : ℝ → ℝ}
    (hs : 0 < s) (hB : 0 < B)
    (p q : ∀ n : ℕ, Segment (a n) (b n))
    (hq : ∀ n, ContinuousOn (q n).v (Icc (a n) (b n)))
    (hv : ∀ n R, R ∈ Ioo (a n) (b n) → (p n).v R ≤ (q n).v R)
    (hlim : ∀ k > 0, Tendsto (fun n => probability (q n).A k) atTop (𝓝 (G k)))
    (hcost : Tendsto (fun n => cost s (probability (p n).A)) atTop (𝓝 C))
    (hcap : ∀ k > 0, G k/(4*B^2*k^2) ≤ D k)
    (hD : IntegrableOn (fun k => D k*weight k) (Ioi 0))
    (hgap : W s*τ/8 < threshold s B - C) :
    1+τ/8 < luminosity D := by
  let T (n : ℕ) := probability (q n).A
  let H (U : ℝ → ℝ) (k : ℝ) := capped B U k*weight k
  let c := 4*B^2*(π^4/15)
  have hc : 0 < c := by unfold c; positivity
  have hi (n : ℕ) : IntegrableOn (H (T n)) (Ioi 0) := capped_integrable hB (q n).bounded
  have hpt : ∀ᵐ k ∂volume.restrict (Ioi 0), Tendsto (fun n => H (T n) k) atTop (𝓝 (H G k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact ((hlim k hk).div_const _).mul_const _
  have hb (n : ℕ) : ∀ᵐ k ∂volume.restrict (Ioi 0), ‖H (T n) k‖ ≤ f₀ k/c := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hg : T n k ∈ Ioc 0 1 := (q n).bounded.probability_range k
    unfold H
    rw [capped_weight hB hk, Real.norm_of_nonneg
      (div_nonneg (mul_nonneg (f₀_pos hk).le hg.1.le) hc.le)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (f₀_pos hk).le hg.2) hc.le
  have hj : IntegrableOn (H G) (Ioi 0) := by
    refine (integrable_f₀.div_const c).mono'
      (aestronglyMeasurable_of_tendsto_ae _ (fun n => (hi n).1) hpt) ?_
    filter_upwards [hpt,ae_all_iff.mpr hb] with k hk hkn
    exact le_of_tendsto hk.norm (.of_forall hkn)
  have he : Tendsto (fun n => luminosity (capped B (T n))) atTop
      (𝓝 (luminosity (capped B G))) := by
    simp_rw [luminosity_weight]
    exact tendsto_integral_of_dominated_convergence (fun k => f₀ k/c)
      (fun n => (hi n).1) (integrable_f₀.div_const c) hb hpt
  have hh (n : ℕ) : W s + threshold s B - cost s (probability (p n).A) ≤
      W s*luminosity (capped B (T n)) := by
    have ho := (p n).gaussian_order (q n) (hq n) (hv n) hs
    have ht := gaussian_tangent hs hB zero_lt_one
      (fun k _ => ((q n).bounded.probability_range k).1)
      (D := capped B (T n)) (fun _ _ => le_rfl) ((q n).bounded.log_integrable hs) (hi n)
    rw [log_one,sub_zero,mul_one,one_mul] at ht
    exact (sub_le_sub_left ho _).trans ht
  have ht := le_of_tendsto_of_tendsto ((tendsto_const_nhds (x := W s+threshold s B)).sub hcost)
    (he.const_mul (W s)) (.of_forall hh)
  have hle : luminosity (capped B G) ≤ luminosity D := by
    rw [luminosity_weight,luminosity_weight]
    exact setIntegral_mono_on hj hD measurableSet_Ioi
      (fun k hk => mul_le_mul_of_nonneg_right (hcap k hk) (weight_pos hk).le)
  apply lt_of_mul_lt_mul_left _ (W_pos hs).le
  linarith only [hgap,ht,mul_le_mul_of_nonneg_left hle (W_pos hs).le]

/-- Exact conversion of the cold certificate margin to the Jensen criterion. -/
theorem cold_margin {τ : ℝ} (ht : τ ≤ 0.11) : W 6.5*τ/8 < 0.0799 := by
  have hu : √π < 1.773 := by
    nlinarith [sq_sqrt pi_pos.le, sqrt_nonneg π,pi_lt_d4]
  have hw := mul_le_mul_of_nonneg_left ht (W_pos (by norm_num : (0:ℝ) < 6.5)).le
  unfold W at hw ⊢
  linarith

end HawkingRadiation.Uniform
