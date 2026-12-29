import HawkingRadiation.QuantileLimit

/-!
# Logarithmic correction to ratios of quantiles

We invert the normalized density in the final paragraph of the spectral-width
argument. The first displacement of the cut is of order τ, so the quadratic
Taylor error of the Planck cumulative is negligible relative to τ² log(1/τ).
The perturbed densities need only be measurable and nonnegative.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace HawkingRadiation.Spectrum

def logScale (t : ℝ) : ℝ := t ^ 2 * log (1 / t)

def linearDensity (μ A k : ℝ) : ℝ :=
  (correction μ A k - powerSlope μ A) * p k

def logDensity (κ k : ℝ) : ℝ := κ * (square k / meanSquare - 1) * p k

def linearCDF (μ A x : ℝ) : ℝ := response μ A x - powerSlope μ A * base x

def logCDF (κ x : ℝ) : ℝ := -(κ / meanSquare) * centered square x

/-- D is the density relative to the Planck law, with total power
normalized to match it. Even a little-o remainder on the logarithmic
scale suffices. -/
structure LogSpectralLimit (τ : ℕ → ℝ) (D : ℕ → ℝ → ℝ) (μ A κ : ℝ) : Prop where
  positive : ∀ n, 0 < τ n
  cold : Tendsto τ atTop (𝓝 0)
  nonneg : ∀ n k, 0 < k → 0 ≤ D n k
  integrable : ∀ n, IntegrableOn (fun k => D n k * p k) (Ioi 0)
  normalized : ∀ n, total (D n) = mass
  l1 : Tendsto (fun n => ∫ k in Ioi 0,
    |(D n k * p k - p k - τ n * linearDensity μ A k) / logScale (τ n) - logDensity κ k|)
    atTop (𝓝 0)

private theorem linearDensity_integrable (μ A : ℝ) :
    IntegrableOn (linearDensity μ A) (Ioi 0) := by
  unfold linearDensity
  simp only [sub_mul, IntegrableOn]
  exact (integrable_correction μ A).sub (integrable_p.const_mul _)

private theorem logDensity_eq (κ k : ℝ) :
    logDensity κ k = -(κ / meanSquare) * ((average square - square k) * p k) := by
  have hn := meanSquare_pos.ne'
  change _ = -(κ / meanSquare) * ((meanSquare - square k) * p k)
  unfold logDensity
  field_simp
  ring

private theorem logDensity_integrable (κ : ℝ) :
    IntegrableOn (logDensity κ) (Ioi 0) := by
  simp only [funext (logDensity_eq κ), sub_mul, IntegrableOn]
  exact ((integrable_p.const_mul _).sub (integrable_moment 2)).const_mul _

private theorem linearDensity_cdf (μ A : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ k in Ioc 0 z, linearDensity μ A k) = linearCDF μ A z := by
  simp only [linearDensity, sub_mul, linearCDF, base]
  rw [integral_sub ((integrable_correction μ A).mono_set Ioc_subset_Ioi_self)
    ((integrable_p.mono_set Ioc_subset_Ioi_self).const_mul _),
    integral_const_mul, correction_cumulative μ A hz, intervalIntegral.integral_of_le hz]

private theorem logDensity_cdf (κ : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    (∫ k in Ioc 0 z, logDensity κ k) = logCDF κ z := by
  simp only [funext (logDensity_eq κ), logCDF, centered, intervalIntegral.integral_of_le hz,
    integral_const_mul]

/-- The Taylor remainder bound uses only differentiability of p at the cut. -/
private theorem base_remainder {x : ℝ} (hx : 0 < x) :
    ∃ C > 0, ∀ᶠ z in 𝓝 x, |base z - base x - (z - x) * p x| ≤ C * (z - x) ^ 2 := by
  have hd : DifferentiableAt ℝ p x :=
    ((differentiableAt_id.pow 3).div (Real.differentiableAt_exp.sub_const 1)
      (exp_sub_one_pos hx).ne')
  obtain ⟨C, hC, h⟩ := hd.isBigO_sub.exists_pos
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h.bound
  refine ⟨C, hC, Metric.eventually_nhds_iff.mpr ⟨ε, hε, ?_⟩⟩
  intro z hz
  have hh : ∀ k ∈ uIoc x z, ‖p k - p x‖ ≤ C * |z - x| := by
    intro k hk
    have hl := Real.dist_le_of_mem_uIcc (uIoc_subset_uIcc hk) left_mem_uIcc
    rw [dist_comm x z] at hl
    have he := hb (hl.trans_lt hz)
    rw [Real.dist_eq, Real.dist_eq] at hl
    simpa only [Real.norm_eq_abs] using he.trans (mul_le_mul_of_nonneg_left hl hC.le)
  have he := intervalIntegral.norm_integral_le_of_norm_le_const hh
  rw [intervalIntegral.integral_sub (continuous_p.intervalIntegrable x z)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, Real.norm_eq_abs,
    ← intervalIntegral.integral_interval_sub_left (continuous_p.intervalIntegrable 0 z)
      (continuous_p.intervalIntegrable 0 x), mul_assoc, ← sq, sq_abs] at he
  exact he

namespace LogSpectralLimit

variable {τ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {μ A κ : ℝ}

theorem scale_pos (h : LogSpectralLimit τ D μ A κ) :
    ∀ᶠ n in atTop, 0 < logScale (τ n) := by
  filter_upwards [h.cold.eventually_lt_const zero_lt_one] with n hn
  rw [logScale, one_div, log_inv]
  exact mul_pos (pow_pos (h.positive n) _) (neg_pos.mpr (log_neg (h.positive n) hn))

theorem scale_small (h : LogSpectralLimit τ D μ A κ) :
    Tendsto (fun n => logScale (τ n) / τ n) atTop (𝓝 0) := by
  have he := (continuous_mul_log.continuousAt.tendsto.comp h.cold).neg
  simp only [Function.comp_def, zero_mul, neg_zero] at he
  apply he.congr'
  filter_upwards with n
  rw [logScale, one_div, log_inv]
  have hn := (h.positive n).ne'
  field_simp

theorem square_small (h : LogSpectralLimit τ D μ A κ) :
    Tendsto (fun n => τ n ^ 2 / logScale (τ n)) atTop (𝓝 0) := by
  have ht : Tendsto τ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.cold, Eventually.of_forall h.positive⟩
  apply (tendsto_neg_atBot_atTop.comp
    (Real.tendsto_log_nhdsGT_zero.comp ht)).inv_tendsto_atTop.congr'
  filter_upwards with n
  rw [logScale, one_div, log_inv, ← div_div, div_self (pow_ne_zero 2 (h.positive n).ne'),
    one_div]
  rfl

theorem moving_cumulative (h : LogSpectralLimit τ D μ A κ) {x : ℝ} (hx : 0 < x)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => (cumulative (D n) (z n) - base (z n) - τ n * linearCDF μ A (z n)) /
      logScale (τ n)) atTop (𝓝 (logCDF κ x)) := by
  have hc : Continuous (logCDF κ) :=
    continuous_const.mul (continuous_centered (continuous_id.pow 2))
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have he := h.l1.add ((hc.continuousAt.tendsto.comp hz).sub_const (logCDF κ x)).norm
  rw [sub_self, norm_zero, zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hz.eventually_const_lt hx] with n hn
  have hi₀ : IntegrableOn (fun k => D n k * p k - p k) (Ioi 0) :=
    Integrable.sub (h.integrable n) integrable_p
  have hi₁ : IntegrableOn (fun k => τ n * linearDensity μ A k) (Ioi 0) :=
    (linearDensity_integrable μ A).const_mul _
  have hi : IntegrableOn (fun k => (D n k * p k - p k - τ n * linearDensity μ A k) /
      logScale (τ n)) (Ioi 0) := (Integrable.sub hi₀ hi₁).div_const _
  have hi' := hi.sub (logDensity_integrable κ)
  have hb := abs_integral_le_integral_abs.trans
    (setIntegral_mono_set hi'.abs (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => (Ioc_subset_Ioi_self : Ioc 0 (z n) ⊆ Ioi 0) hx))
  simp only [Pi.sub_apply] at hb
  rw [integral_sub (IntegrableOn.mono_set hi Ioc_subset_Ioi_self)
    ((logDensity_integrable κ).mono_set Ioc_subset_Ioi_self), integral_div,
    integral_sub (hi₀.mono_set Ioc_subset_Ioi_self) (hi₁.mono_set Ioc_subset_Ioi_self),
    integral_sub ((h.integrable n).mono_set Ioc_subset_Ioi_self)
      (integrable_p.mono_set Ioc_subset_Ioi_self), integral_const_mul,
    linearDensity_cdf μ A hn.le, logDensity_cdf κ hn.le,
    ← intervalIntegral.integral_of_le (f := p) hn.le] at hb
  refine (norm_sub_le_norm_sub_add_norm_sub _ (logCDF κ (z n)) _).trans
    (add_le_add_left ?_ _)
  rw [Real.norm_eq_abs]
  exact hb

/-- Uniform Taylor control along any cuts whose displacement divided by τ
converges. This estimate does not need a rate in the first displacement. -/
private theorem moving_error (h : LogSpectralLimit τ D μ A κ) {x b : ℝ} (hx : 0 < x)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x))
    (hs : Tendsto (fun n => (z n - x) / τ n) atTop (𝓝 b)) :
    Tendsto (fun n => (base (z n) - base x - (z n - x) * p x +
      τ n * (linearCDF μ A (z n) - linearCDF μ A x)) / logScale (τ n)) atTop (𝓝 0) := by
  obtain ⟨C, _, hc⟩ := base_remainder hx
  have hd : DifferentiableAt ℝ (linearCDF μ A) x :=
    (hasDerivAt_response μ A hx).differentiableAt.sub
      ((hasDerivAt_base x).const_mul _).differentiableAt
  obtain ⟨K, _, hk⟩ := hd.isBigO_sub.exists_pos
  have he := h.square_small.mul (((hs.pow 2).const_mul C).add (hs.abs.const_mul K))
  rw [zero_mul] at he
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [h.scale_pos, hz.eventually hc, hz.eventually hk.bound] with n hn hc' hk'
  simp only [Real.norm_eq_abs] at hk'
  have ht := h.positive n
  rw [Function.comp_apply, abs_div, abs_of_pos hn, abs_div, abs_of_pos ht]
  apply le_trans (b := (C * (z n - x) ^ 2 + τ n * (K * |z n - x|)) / logScale (τ n))
  · apply div_le_div_of_nonneg_right _ hn.le
    refine (abs_add_le ..).trans (add_le_add hc' ?_)
    rw [abs_mul, abs_of_pos ht]
    exact mul_le_mul_of_nonneg_left hk' ht.le
  · apply le_of_eq
    field_simp

private theorem linearCDF_eq (μ A : ℝ) {x : ℝ} (hx : 0 < x) :
    linearCDF μ A x = -(x * quantileSlope μ A x * p x) := by
  have hn := (flux_pos hx).ne'
  rw [linearCDF, response, quantileSlope, R, momentRatio]
  rw [show x * (1 / A - delta μ A * (centered id x / flux x)) * p x =
    flux x * (1 / A - delta μ A * (centered id x / flux x)) by unfold flux; ring]
  field_simp
  ring

private theorem logCDF_eq (κ : ℝ) {x : ℝ} (hx : 0 < x) :
    logCDF κ x = -(flux x * (κ * R2 x)) := by
  have hn := (flux_pos hx).ne'
  have hp := meanSquare_pos
  rw [logCDF, R2, momentRatio]
  field_simp

/-- Subtracting the linear motion leaves a test-cut excess with slope xp(x). -/
theorem test_cut (h : LogSpectralLimit τ D μ A κ) {x : ℝ} (hx : 0 < x) (c : ℝ) :
    Tendsto (fun n => (cumulative (D n)
      (x * (1 + τ n * quantileSlope μ A x + logScale (τ n) * c)) - base x) /
      logScale (τ n)) atTop (𝓝 (flux x * (c - κ * R2 x))) := by
  let z (n : ℕ) := x * (1 + τ n * quantileSlope μ A x + logScale (τ n) * c)
  have hs : Tendsto (fun n => (z n - x) / τ n) atTop (𝓝 (x * quantileSlope μ A x)) := by
    have e := (((h.scale_small.mul_const c).const_add (quantileSlope μ A x)).const_mul x)
    rw [zero_mul, add_zero] at e
    apply e.congr'
    filter_upwards with n
    have ht := h.positive n
    unfold z
    field_simp
    ring
  have hz : Tendsto z atTop (𝓝 x) := by
    have e := (hs.mul h.cold).add_const x
    rw [mul_zero, zero_add] at e
    apply e.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h.positive n).ne', sub_add_cancel]
  have e := ((h.moving_cumulative hx hz).add (h.moving_error hx hz hs)).add_const (flux x * c)
  rw [add_zero, logCDF_eq κ hx, show -(flux x * (κ * R2 x)) + flux x * c =
    flux x * (c - κ * R2 x) by ring] at e
  apply e.congr'
  filter_upwards [h.scale_pos] with n hn
  rw [linearCDF_eq μ A hx]
  unfold z flux
  field_simp
  ring

private theorem cumulative_mono (h : LogSpectralLimit τ D μ A κ) (n : ℕ) :
    Monotone (cumulative (D n)) := by
  intro x y hxy
  apply setIntegral_mono_set ((h.integrable n).mono_set Ioc_subset_Ioi_self)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    exact mul_nonneg (h.nonneg n k hk.1) (p_pos hk.1).le
  · exact Eventually.of_forall fun _ hz => ⟨hz.1, hz.2.trans hxy⟩

theorem quantile_limit (h : LogSpectralLimit τ D μ A κ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {X : ℕ → ℝ} (hX : ∀ n, IsQuantile (D n) u (X n)) :
    Tendsto (fun n => (X n / quantile u hu - 1 - τ n * quantileSlope μ A (quantile u hu)) /
      logScale (τ n)) atTop (𝓝 (κ * R2 (quantile u hu))) := by
  obtain ⟨hx, hx'⟩ := quantile_spec hu
  have heq (n : ℕ) : base (quantile u hu) = cumulative (D n) (X n) := by
    rw [hx', (hX n).2, h.normalized n]
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hc' := mul_neg_of_pos_of_neg (flux_pos hx) (sub_neg.mpr hc)
    filter_upwards [h.scale_pos, (h.test_cut hx c).eventually_lt_const hc'] with n hn h₁
    have he := (div_lt_iff₀ hn).mp h₁
    rw [zero_mul, heq n] at he
    have hl := lt_of_not_ge (fun hle => (sub_neg.mp he).not_ge (h.cumulative_mono n hle))
    rw [lt_div_iff₀ hn, lt_sub_iff_add_lt, lt_sub_iff_add_lt, lt_div_iff₀ hx]
    linarith
  · intro c hc
    have hc' := mul_pos (flux_pos hx) (sub_pos.mpr hc)
    filter_upwards [h.scale_pos, (h.test_cut hx c).eventually_const_lt hc'] with n hn h₁
    have he := (div_pos_iff_of_pos_right hn).mp h₁
    rw [heq n] at he
    have hl := lt_of_not_ge (fun hle => (sub_pos.mp he).not_ge (h.cumulative_mono n hle))
    rw [div_lt_iff₀ hn, sub_lt_iff_lt_add, sub_lt_iff_lt_add, div_lt_iff₀ hx]
    linarith

theorem linear_limit (h : LogSpectralLimit τ D μ A κ) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {X : ℕ → ℝ} (hX : ∀ n, IsQuantile (D n) u (X n)) :
    Tendsto (fun n => (X n / quantile u hu - 1) / τ n) atTop
      (𝓝 (quantileSlope μ A (quantile u hu))) := by
  have he := ((h.quantile_limit hu hX).mul h.scale_small).add_const
    (quantileSlope μ A (quantile u hu))
  rw [mul_zero, zero_add] at he
  apply he.congr'
  filter_upwards [h.scale_pos] with n hn
  have ht := h.positive n
  field_simp
  ring

/-- At logarithmic order the denominator's first displacement contributes
only O(τ²), so the ratio coefficient is the difference of the two limits. -/
theorem interquantile_limit (h : LogSpectralLimit τ D μ A κ)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    {X Y : ℕ → ℝ} (hX : ∀ n, IsQuantile (D n) u (X n))
    (hY : ∀ n, IsQuantile (D n) v (Y n)) :
    Tendsto (fun n => ((Y n / X n) / (quantile v hv / quantile u hu) - 1 -
      τ n * widthSlope μ A (quantile u hu) (quantile v hv)) / logScale (τ n))
      atTop (𝓝 (κ * (R2 (quantile v hv) - R2 (quantile u hu)))) := by
  have h₁ := h.linear_limit hu hX
  have hn : Tendsto (fun n => X n / quantile u hu) atTop (𝓝 1) := by
    have e := (h₁.mul h.cold).add_const 1
    rw [mul_zero, zero_add] at e
    apply e.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h.positive n).ne', sub_add_cancel]
  have hl := ((h.quantile_limit hv hY).sub (h.quantile_limit hu hX)).sub
    ((h₁.mul h.square_small).mul_const (widthSlope μ A (quantile u hu) (quantile v hv)))
  have he := hl.div hn one_ne_zero
  rw [mul_zero, zero_mul, sub_zero, div_one, ← mul_sub] at he
  apply he.congr'
  filter_upwards [h.scale_pos] with n hp
  have nx := (hX n).1.ne'
  have qu := (quantile_spec hu).1.ne'
  have qv := (quantile_spec hv).1.ne'
  have ht := h.positive n
  simp only [Pi.div_apply, widthSlope]
  field_simp
  ring

/-- For RN this gives a strictly wider relative ratio even though its
first slope vanishes. For the smoothed minimizer the same strict inequality
holds after subtracting the first slope. -/
theorem eventually_above_linear (h : LogSpectralLimit τ D μ A κ) (hk : 0 < κ)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) (huv : u < v)
    {X Y : ℕ → ℝ} (hX : ∀ n, IsQuantile (D n) u (X n))
    (hY : ∀ n, IsQuantile (D n) v (Y n)) :
    ∀ᶠ n in atTop, 1 + τ n * widthSlope μ A (quantile u hu) (quantile v hv) <
      (Y n / X n) / (quantile v hv / quantile u hu) := by
  have hi := widthLogSlope_pos hk (quantile_spec hu).1 (quantile_lt hu hv huv)
  filter_upwards [h.scale_pos, (h.interquantile_limit hu hv hX hY).eventually_const_lt hi]
    with n hn he
  linarith [(div_pos_iff_of_pos_right hn).mp he]

end LogSpectralLimit

end HawkingRadiation.Spectrum
