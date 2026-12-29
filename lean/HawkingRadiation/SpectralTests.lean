import HawkingRadiation.ColdEquality
import HawkingRadiation.SlopeBounds

/-! # Spectral tests at the certified optimum

Every family of moving frequency windows with a uniformly positive
first Planck moment sees a strict reduction relative to the charged
reference. Quantiles move down while their ratios increase.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {e : ℕ → Exterior} {t τ : ℕ → ℝ} {D E : ℕ → ℝ → ℝ}

theorem ThermalSequence.total_spectrum (s : ThermalSequence e t D)
    (hn : ∀ n k, 0 < k → 0 ≤ D n k) (hle : ∀ n k, 0 < k → D n k ≤ E n k)
    (hi : ∀ n, FinitePower (E n))
    (he : Tendsto (slope e (luminosity ∘ E)) atTop (𝓝 sigmaStar)) :
    Spectrum.SpectralLimit (fun n => (e n).τ) E muStar AStar := by
  have hp : ∀ᶠ n in atTop, luminosity (D n) ≤ luminosity (E n) := by
    filter_upwards with n
    rw [luminosity_integral,luminosity_integral]
    apply integral_mono_ae (s.radiation n).sphere (hi n)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact mul_le_mul_of_nonneg_right (hle n k hk) (weight_pos hk).le
  have hs := s.spectrum (s.spherical_limit hp he) hn
  refine hs.of_larger hle (fun n => (hi n).raw) ?_
  rw [slope_eq_cost]
  apply (he.mul_const Spectrum.mass).congr'
  filter_upwards with n
  have hτ := (e n).temperature.1
  have hm := Spectrum.mass_pos
  rw [slope,Function.comp_apply,luminosity]
  field_simp

namespace Spectrum.SpectralLimit

variable (h : SpectralLimit τ D muStar AStar) (hr : SpectralLimit τ E 2 1)

include h hr

theorem moving_windows (S : ℕ → Set ℝ) (hs : ∀ n, S n ⊆ Ioi 0)
    (hm : ∀ n, MeasurableSet (S n)) {δ : ℝ} (hd : 0 < δ)
    (hb : ∀ᶠ n in atTop, δ ≤ ∫ k in S n, k*p k) :
    ∀ᶠ n in atTop, (∫ k in S n, D n k*p k) + 0.01*τ n*δ < ∫ k in S n, E n k*p k := by
  have hi : IntegrableOn (fun k => k*p k) (Ioi 0) := by simpa using integrable_moment 1
  have hd' : 0 < 0.001*δ := by positivity
  have hl := (h.bands S hs).sub (hr.bands S hs)
  rw [sub_self] at hl
  filter_upwards [hb,hl.eventually_lt_const hd'] with n hn hn'
  have hu := ((integrable_correction 2 1).mono_set (hs n))
  have hv := ((integrable_correction muStar AStar).mono_set (hs n))
  have he : (∫ k in S n, 0.011*(k*p k)) ≤
      ∫ k in S n, correction 2 1 k*p k - correction muStar AStar k*p k := by
    apply setIntegral_mono_on ((hi.mono_set (hs n)).const_mul _) (hu.sub hv) (hm n)
    intro k hk
    have hp := hs n hk
    simp only [Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_right (every_frequency hp).le (p_pos hp).le]
  rw [integral_const_mul,integral_sub hu hv] at he
  have ht := h.positive n
  field_simp at hn'
  linarith only [hn',mul_le_mul_of_nonneg_left he ht.le,mul_le_mul_of_nonneg_left hn ht.le]

/-- Any positive-measure frequency set, including disconnected or
unbounded windows, has strictly less power eventually. -/
theorem fixed_window {S : Set ℝ} (hs : S ⊆ Ioi 0) (hm : MeasurableSet S)
    (hp : 0 < volume S) :
    ∀ᶠ n in atTop, (∫ k in S, D n k*p k) < ∫ k in S, E n k*p k := by
  have hi : IntegrableOn (fun k => k*p k) (Ioi 0) := by simpa using integrable_moment 1
  have hd : 0 < ∫ k in S, k*p k := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hi.mono_set hs)).mpr ?_
    · filter_upwards [ae_restrict_mem hm] with k hk
      exact (mul_pos (hs hk) (p_pos (hs hk))).le
    · exact hp.trans_le (measure_mono fun k hk =>
        ⟨(mul_pos (hs hk) (p_pos (hs hk))).ne',hk⟩)
  filter_upwards [h.moving_windows hr (fun _ => S) (fun _ => hs) (fun _ => hm) hd
    (Eventually.of_forall fun _ => le_rfl)] with n hn
  have ht := h.positive n
  exact lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) hn

theorem fixed_quantile {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) {X U : ℕ → ℝ}
    (hx : ∀ n, IsQuantile (D n) u (X n)) (hu' : ∀ n, IsQuantile (E n) u (U n)) :
    ∀ᶠ n in atTop, X n < U n := by
  have hlt : quantileSlope muStar AStar (quantile u hu) < quantileSlope 2 1 (quantile u hu) := by
    refine (quantile_enclosure (quantile_spec hu).1).2.trans ?_
    norm_num [quantileSlope,delta]
  filter_upwards [(h.quantile_limit hu hx).eventually_lt (hr.quantile_limit hu hu') hlt]
    with n hn
  exact (div_lt_div_iff_of_pos_right (quantile_spec hu).1).mp
    ((sub_lt_sub_iff_right 1).mp ((div_lt_div_iff_of_pos_right (h.positive n)).mp hn))

theorem quantile_pair {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : u < v) {X Y U V : ℕ → ℝ} (hx : ∀ n, IsQuantile (D n) u (X n))
    (hy : ∀ n, IsQuantile (D n) v (Y n)) (hu' : ∀ n, IsQuantile (E n) u (U n))
    (hv' : ∀ n, IsQuantile (E n) v (V n)) :
    ∀ᶠ n in atTop, X n < U n ∧ Y n < V n ∧ V n / U n < Y n / X n :=
  (h.fixed_quantile hr hu hx hu').and ((h.fixed_quantile hr hv hy hv').and
    (h.eventually_wider hr muStar_lt hu hv huv hx hy hu' hv'))

end Spectrum.SpectralLimit
end HawkingRadiation
