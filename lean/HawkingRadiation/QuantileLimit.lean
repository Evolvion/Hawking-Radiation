import HawkingRadiation.QuantileSecond
import HawkingRadiation.SpectrumConvergence

/-!
# Inversion of the spectral expansion

Assuming the L¹ spectral expansion, we prove the moving quantile asymptotic
by squeezing between moving test cuts. Neither local uniform convergence of the
perturbed spectra nor differentiability of their quantiles is assumed.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace HawkingRadiation.Spectrum

/-- Unnormalized cumulative Planck power. -/
def base (x : ℝ) : ℝ := ∫ k in (0 : ℝ)..x, p k

theorem continuous_base : Continuous base :=
  intervalIntegral.continuous_primitive continuous_p.intervalIntegrable 0

theorem hasDerivAt_base (x : ℝ) : HasDerivAt base (p x) x :=
  intervalIntegral.integral_hasDerivAt_right (continuous_p.intervalIntegrable 0 x)
    (continuous_p.stronglyMeasurableAtFilter _ _) continuous_p.continuousAt

theorem base_tendsto : Tendsto base atTop (𝓝 mass) :=
  intervalIntegral_tendsto_integral_Ioi 0 integrable_p tendsto_id

theorem base_strictMono : StrictMonoOn base (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_base.continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_base x).deriv]
  exact p_pos hx

theorem existsUnique_quantile {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    ∃! x : ℝ, 0 < x ∧ base x = u * mass := by
  have ht := base_tendsto.eventually_const_lt (show u * mass < mass from
    mul_lt_of_lt_one_left mass_pos hu.2)
  obtain ⟨b, hb, hbp⟩ := (ht.and (eventually_gt_atTop 0)).exists
  have h₀ : base 0 < u * mass := by simpa [base] using mul_pos hu.1 mass_pos
  obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hbp.le continuous_base.continuousOn
    (show u * mass ∈ Icc (base 0) (base b) from ⟨h₀.le, hb.le⟩)
  have hxp : 0 < x := hx.1.lt_of_ne (by rintro rfl; exact h₀.ne hx')
  refine ⟨x, ⟨hxp, hx'⟩, ?_⟩
  exact fun y hy => base_strictMono.injOn hy.1.le hxp.le (hy.2.trans hx'.symm)

def quantile (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : ℝ :=
  (existsUnique_quantile hu).exists.choose

theorem quantile_spec {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < quantile u hu ∧ base (quantile u hu) = u * mass :=
  (existsUnique_quantile hu).exists.choose_spec

theorem quantile_lt {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (huv : u < v) : quantile u hu < quantile v hv := by
  have h₁ := quantile_spec hu
  have h₂ := quantile_spec hv
  apply (base_strictMono.lt_iff_lt h₁.1.le h₂.1.le).mp
  rw [h₁.2, h₂.2]
  exact mul_lt_mul_of_pos_right huv mass_pos

/-- Spectral correction to total power, expressed using the Planck mean. -/
def powerSlope (μ A : ℝ) : ℝ := 3 / A - delta μ A * mean

/-- Primitive of the unnormalized first-order spectral correction. -/
def response (μ A x : ℝ) : ℝ :=
  powerSlope μ A * base x - flux x / A + delta μ A * centered id x

theorem continuous_response (μ A : ℝ) : Continuous (response μ A) :=
  ((continuous_const.mul continuous_base).sub (continuous_flux.div_const A)).add
    (continuous_const.mul (continuous_centered continuous_id))

theorem hasDerivAt_response (μ A : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (response μ A) (correction μ A x * p x) x := by
  refine ((((hasDerivAt_base x).const_mul (powerSlope μ A)).sub
    ((hasDerivAt_flux hx).div_const A)).add
    ((hasDerivAt_centered continuous_id x).const_mul (delta μ A))).congr_deriv ?_
  rw [correction_eq, powerSlope, mean, id_eq]
  ring

theorem integrable_correction (μ A : ℝ) :
    IntegrableOn (fun k => correction μ A k * p k) (Ioi 0) := by
  have h : IntegrableOn (fun k => k * p k) (Ioi 0) := by simpa using integrable_moment 1
  refine Integrable.mono' (Integrable.const_mul h (|μ| / 4 + |A⁻¹| / 2))
    (((correction_continuousOn μ A).mul continuous_p.continuousOn).aestronglyMeasurable
      measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (p_pos hk'), ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (p_pos hk').le
  refine (abs_add_le (μ * k / 4) (b k / A)).trans ?_
  rw [abs_div, abs_mul, abs_of_pos hk', abs_of_pos (by norm_num : (0 : ℝ) < 4),
    div_eq_mul_inv (b k) A, abs_mul, abs_of_pos (b_pos hk')]
  nlinarith [mul_le_mul_of_nonneg_right (b_lt_half hk').le (abs_nonneg A⁻¹)]

theorem correction_total (μ A : ℝ) :
    (∫ k in Ioi 0, correction μ A k * p k) = powerSlope μ A * mass := by
  have h := ((base_tendsto.const_mul (powerSlope μ A)).sub (flux_tendsto.div_const A)).add
    ((centered_tendsto (w := id) (by simpa using integrable_moment 1)).const_mul (delta μ A))
  have hl : Tendsto (response μ A) atTop (𝓝 (powerSlope μ A * mass)) := by
    rw [zero_div, sub_zero, mul_zero, add_zero] at h
    exact h
  have h₀ : response μ A 0 = 0 := by simp [response, base, flux, centered]
  simpa only [h₀, sub_zero] using integral_Ioi_of_hasDerivAt_of_tendsto
    (continuous_response μ A).continuousAt.continuousWithinAt
    (fun _ hx => hasDerivAt_response μ A hx) (integrable_correction μ A) hl

theorem correction_cumulative (μ A : ℝ) {x : ℝ} (hx : 0 ≤ x) :
    (∫ k in Ioc 0 x, correction μ A k * p k) = response μ A x := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mpr
    ((integrable_correction μ A).mono_set Ioc_subset_Ioi_self)
  rw [← intervalIntegral.integral_of_le hx]
  have h₀ : response μ A 0 = 0 := by simp [response, base, flux, centered]
  simpa only [h₀, sub_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
      (continuous_response μ A).continuousOn (fun _ hu => hasDerivAt_response μ A hu.1) hi

/-- A nonnegative spectral factor with the L¹ expansion in the paper.
The normalization of p cancels throughout, so this is equivalent to using
the probability density. -/
structure SpectralLimit (τ : ℕ → ℝ) (D : ℕ → ℝ → ℝ) (μ A : ℝ) : Prop where
  positive : ∀ n, 0 < τ n
  cold : Tendsto τ atTop (𝓝 0)
  nonneg : ∀ n k, 0 < k → 0 ≤ D n k
  integrable : ∀ n, IntegrableOn (fun k => D n k * p k) (Ioi 0)
  l1 : Tendsto (fun n => ∫ k in Ioi 0,
    |(D n k * p k - p k) / τ n - correction μ A k * p k|) atTop (𝓝 0)

/-- Stability on arbitrary moving bands, including the two unbounded endpoints. -/
theorem SpectralLimit.bands {τ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {μ A : ℝ}
    (h : SpectralLimit τ D μ A) (s : ℕ → Set ℝ) (hs : ∀ n, s n ⊆ Ioi 0) :
    Tendsto (fun n => ((∫ k in s n, D n k * p k) - ∫ k in s n, p k) / τ n -
      ∫ k in s n, correction μ A k * p k) atTop (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds h.l1 (fun _ => abs_nonneg _) ?_
  intro n
  have h₁ := (h.integrable n).mono_set (hs n)
  have h₂ := integrable_p.mono_set (hs n)
  have h₃ := (integrable_correction μ A).mono_set (hs n)
  have h₄ : IntegrableOn (fun k => (D n k * p k - p k) / τ n) (s n) :=
    (Integrable.sub h₁ h₂).div_const _
  have h₅ : IntegrableOn (fun k => (D n k * p k - p k) / τ n - correction μ A k * p k)
      (Ioi 0) := ((Integrable.sub (h.integrable n) integrable_p).div_const _).sub
        (integrable_correction μ A)
  change |((∫ k in s n, D n k * p k) - ∫ k in s n, p k) / τ n -
    ∫ k in s n, correction μ A k * p k| ≤ _
  rw [← integral_sub h₁ h₂, ← integral_div, ← integral_sub h₄ h₃]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_set h₅.abs
    (Eventually.of_forall fun _ => abs_nonneg _) (Eventually.of_forall fun _ hx => hs n hx))

def cumulative (D : ℝ → ℝ) (x : ℝ) : ℝ := ∫ k in Ioc 0 x, D k * p k

def total (D : ℝ → ℝ) : ℝ := ∫ k in Ioi 0, D k * p k

/-- A quantile of scaled frequency. The definition allows nonunique
quantiles for the perturbed distributions. -/
def IsQuantile (D : ℝ → ℝ) (u x : ℝ) : Prop :=
  0 < x ∧ cumulative D x = u * total D

namespace SpectralLimit

variable {τ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {μ A : ℝ}

theorem cumulative_mono (h : SpectralLimit τ D μ A) (n : ℕ) :
    Monotone (cumulative (D n)) := by
  intro x y hxy
  apply setIntegral_mono_set ((h.integrable n).mono_set Ioc_subset_Ioi_self)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    exact mul_nonneg (h.nonneg n k hk.1) (p_pos hk.1).le
  · exact Eventually.of_forall fun _ hz => ⟨hz.1, hz.2.trans hxy⟩

theorem total_limit (h : SpectralLimit τ D μ A) :
    Tendsto (fun n => (total (D n) - mass) / τ n) atTop (𝓝 (powerSlope μ A * mass)) := by
  have ht := h.bands (fun _ => Ioi 0) (fun _ => Subset.rfl)
  simp only [correction_total] at ht
  have h' := ht.add_const (powerSlope μ A * mass)
  simp only [sub_add_cancel, zero_add] at h'
  exact h'

theorem moving_cumulative (h : SpectralLimit τ D μ A) {x : ℝ} (hx : 0 < x)
    {z : ℕ → ℝ} (hz : Tendsto z atTop (𝓝 x)) :
    Tendsto (fun n => (cumulative (D n) (z n) - base (z n)) / τ n) atTop
      (𝓝 (response μ A x)) := by
  have hb := h.bands (fun n => Ioc 0 (z n)) (fun _ => Ioc_subset_Ioi_self)
  have he := hb.add ((continuous_response μ A).continuousAt.tendsto.comp hz)
  rw [zero_add] at he
  apply he.congr'
  filter_upwards [hz.eventually_const_lt hx] with n hn
  simp only [Function.comp_apply, correction_cumulative μ A hn.le,
    sub_add_cancel, cumulative, base, intervalIntegral.integral_of_le hn.le]

/-- At the cut x(1+τc), the excess above a prescribed fraction of the
total power has the sign of c minus the quantile slope. -/
theorem test_cut (h : SpectralLimit τ D μ A) {x u : ℝ} (hx : 0 < x)
    (hu : base x = u * mass) (c : ℝ) :
    Tendsto (fun n => (cumulative (D n) (x * (1 + τ n * c)) - u * total (D n)) / τ n)
      atTop (𝓝 (flux x * (c - quantileSlope μ A x))) := by
  let z (t : ℝ) := x * (1 + t * c)
  have hz : z 0 = x := by simp [z]
  have zd : HasDerivAt z (x * c) 0 := by
    refine ((((hasDerivAt_id' (0 : ℝ)).mul_const c).const_add 1).const_mul x).congr_deriv ?_
    ring
  have zt : Tendsto (z ∘ τ) atTop (𝓝 x) := hz ▸ zd.continuousAt.tendsto.comp h.cold
  have td : Tendsto τ atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨h.cold, Eventually.of_forall fun n => (h.positive n).ne'⟩
  have db := ((hasDerivAt_base (z 0)).comp 0 zd).tendsto_slope_zero.comp td
  simp only [Function.comp_def, zero_add, hz, smul_eq_mul, hu] at db
  have he := ((h.moving_cumulative hx zt).add db).sub (h.total_limit.const_mul u)
  have heq : response μ A x + p x * (x * c) - u * (powerSlope μ A * mass) =
      flux x * (c - quantileSlope μ A x) := by
    unfold response quantileSlope R momentRatio
    rw [hu]
    have hn := (flux_pos hx).ne'
    rw [show p x * (x * c) = flux x * c by unfold flux; ring]
    field_simp
    ring
  rw [heq] at he
  apply he.congr'
  filter_upwards with n
  simp only [Function.comp_apply, z]
  ring

/-- Invert the expansion without dividing by the slope of a perturbed CDF. -/
theorem quantile_limit (h : SpectralLimit τ D μ A) {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1)
    {X : ℕ → ℝ} (hX : ∀ n, IsQuantile (D n) u (X n)) :
    Tendsto (fun n => (X n / quantile u hu - 1) / τ n) atTop
      (𝓝 (quantileSlope μ A (quantile u hu))) := by
  obtain ⟨hx, hx'⟩ := quantile_spec hu
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hc' := mul_neg_of_pos_of_neg (flux_pos hx) (sub_neg.mpr hc)
    filter_upwards [(h.test_cut hx hx' c).eventually_lt_const hc'] with n hn
    have he := (div_lt_iff₀ (h.positive n)).mp hn
    rw [zero_mul, ← (hX n).2] at he
    have hl := lt_of_not_ge (fun hle => (sub_neg.mp he).not_ge (h.cumulative_mono n hle))
    rw [lt_div_iff₀ (h.positive n), lt_sub_iff_add_lt, lt_div_iff₀ hx]
    linarith
  · intro c hc
    have hc' := mul_pos (flux_pos hx) (sub_pos.mpr hc)
    filter_upwards [(h.test_cut hx hx' c).eventually_const_lt hc'] with n hn
    have he := (div_pos_iff_of_pos_right (h.positive n)).mp hn
    rw [← (hX n).2] at he
    have hl := lt_of_not_ge (fun hle => (sub_pos.mp he).not_ge (h.cumulative_mono n hle))
    rw [div_lt_iff₀ (h.positive n), sub_lt_iff_lt_add, div_lt_iff₀ hx]
    linarith

/-- First-order response of a ratio of energy quantiles. The common
physical frequency scale cancels from the ratio. -/
theorem interquantile_limit (h : SpectralLimit τ D μ A)
    {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    {X Y : ℕ → ℝ} (hX : ∀ n, IsQuantile (D n) u (X n))
    (hY : ∀ n, IsQuantile (D n) v (Y n)) :
    Tendsto (fun n => ((Y n / X n) / (quantile v hv / quantile u hu) - 1) / τ n)
      atTop (𝓝 (widthSlope μ A (quantile u hu) (quantile v hv))) := by
  have h₁ := h.quantile_limit hu hX
  have h₂ := h.quantile_limit hv hY
  have hn : Tendsto (fun n => X n / quantile u hu) atTop (𝓝 1) := by
    have e := (h₁.mul h.cold).add_const 1
    rw [mul_zero, zero_add] at e
    apply e.congr'
    filter_upwards with n
    simp only [div_mul_cancel₀ _ (h.positive n).ne', sub_add_cancel]
  have hr := (h₂.sub h₁).div hn one_ne_zero
  rw [div_one] at hr
  apply hr.congr'
  filter_upwards with n
  have nx := (hX n).1.ne'
  have qu := (quantile_spec hu).1.ne'
  have qv := (quantile_spec hv).1.ne'
  have nt := (h.positive n).ne'
  simp only [Pi.div_apply]
  field_simp
  ring

end SpectralLimit

/-! ## A uniform enclosure for every first-order quantile displacement -/

private theorem gamma_value (n : ℕ) :
    (∫ k in Ioi 0, exp (-k) * k ^ n) = n.factorial := by
  have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial, add_sub_cancel_right] at h
  simpa only [Real.rpow_natCast] using h.symm

theorem mass_le_eight : mass ≤ 8 := by
  have h : p ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun k : ℝ => exp (-k) * k ^ 3 + exp (-k) * k ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    simpa only [mul_add] using p_le hk
  have hi := integral_mono_ae integrable_p (Integrable.add (gamma_int 3) (gamma_int 2)) h
  change (∫ k in Ioi 0, p k) ≤ _
  simp only [Pi.add_apply] at hi
  rw [integral_add (gamma_int 3) (gamma_int 2), gamma_value, gamma_value] at hi
  norm_num [Nat.factorial] at hi
  exact hi

/-- The gap between q(k) and k yields a bound on the mean without
computing either zeta value. We use (q-k)p ≥ k⁴ exp(-2k). -/
theorem mean_le : mean ≤ 125 / 32 := by
  let g (u : ℝ) := exp (-u) * u ^ 4
  have hg : IntegrableOn (fun k : ℝ => g (2 * k)) (Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff _ _ (by norm_num), mul_zero]
    exact gamma_int 4
  have he : (∫ k in Ioi 0, g (2 * k)) = 12 := by
    rw [integral_comp_mul_left_Ioi g 0 (by norm_num), mul_zero]
    unfold g
    rw [gamma_value]
    norm_num [Nat.factorial]
  have hi : IntegrableOn (fun k => k * p k) (Ioi 0) := by simpa using integrable_moment 1
  have hle : (fun k : ℝ => g (2 * k) / 16) ≤ᵐ[volume.restrict (Ioi 0)]
      (fun k => correction 2 1 k * p k - k * p k + p k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk' : 0 < k := hk
    have hp := exp_sub_one_pos hk'
    have h₀ : correction 2 1 k * p k - k * p k + p k = k ^ 4 / (exp k - 1) ^ 2 := by
      rw [correction_eq, delta, q, p]
      field_simp
      ring
    rw [h₀]
    have h₁ : g (2 * k) / 16 = k ^ 4 / exp k ^ 2 := by
      unfold g
      rw [exp_neg, two_mul, exp_add]
      ring
    rw [h₁]
    apply div_le_div_of_nonneg_left (by positivity) (pow_pos hp 2)
    exact pow_le_pow_left₀ hp.le (by linarith) _
  have hb := integral_mono_ae (Integrable.div_const hg 16)
    ((Integrable.sub (integrable_correction 2 1) hi).add integrable_p) hle
  have hm : (∫ k in Ioi 0, k * p k) = mean * mass :=
    (div_mul_cancel₀ _ mass_pos.ne').symm
  simp only [Pi.add_apply, Pi.sub_apply] at hb
  have hd : IntegrableOn (fun k => correction 2 1 k * p k - k * p k) (Ioi 0) :=
    Integrable.sub (integrable_correction 2 1) hi
  rw [integral_div, he, integral_add hd
    integrable_p, integral_sub (integrable_correction 2 1) hi, correction_total, hm, ← mass,
    powerSlope, delta] at hb
  apply le_of_mul_le_mul_right _ mass_pos
  nlinarith [mass_le_eight]

/-- These rational bounds use only the displayed enclosures for μ and A. -/
theorem quantileSlope_bounds {μ A x : ℝ} (hμ : 1.91654 ≤ μ) (hμ' : μ ≤ 1.91655)
    (hA : 0.98203 ≤ A) (hA' : A ≤ 0.98204) (hx : 0 < x) :
    0.979 < quantileSlope μ A x ∧ quantileSlope μ A x < 0.989 := by
  have ha : 0 < A := by linarith
  have hlo : 1.01828 < 1 / A := (lt_div_iff₀ ha).mpr (by linarith)
  have hhi : 1 / A < 1.01831 := (div_lt_iff₀ ha).mpr (by linarith)
  have hdv : delta μ A = (2 * (1 / A) - μ) / 4 := by unfold delta; ring
  have hd : 0 < delta μ A := by rw [hdv]; linarith
  obtain ⟨hl, hh⟩ := R_bounds hx
  have hr : R x < 125 / 96 := by linarith [mean_le]
  have hl' := mul_lt_mul_of_pos_left hl hd
  have hh' := mul_lt_mul_of_pos_left hr hd
  unfold quantileSlope
  rw [hdv] at hl' hh' ⊢
  constructor <;> linarith

namespace SpectralLimit

variable {τ : ℕ → ℝ} {D E : ℕ → ℝ → ℝ} {μ A : ℝ}

/-- The final L¹ step of spectral rigidity. Local uniform convergence
is more than needed here. Pointwise convergence and the two averaged
limits suffice. -/
theorem of_pointwise (hμ : 0 ≤ μ) (hA : 0 < A) (ht : ∀ n, 0 < τ n)
    (hc : Tendsto τ atTop (𝓝 0)) (hn : ∀ n k, 0 < k → 0 ≤ D n k)
    (hi : ∀ n, IntegrableOn (fun k => D n k * p k) (Ioi 0))
    (hpt : ∀ k, 0 < k → Tendsto (fun n => (D n k - 1) / τ n) atTop (𝓝 (correction μ A k)))
    (hs : Tendsto (fun n => (total (D n) - mass) / τ n) atTop (𝓝 (powerSlope μ A * mass)))
    (hneg : Tendsto (fun n => ∫ k in Ioi 0,
      max (-((D n k * p k - p k) / τ n)) 0) atTop (𝓝 0)) :
    SpectralLimit τ D μ A := by
  refine ⟨ht, hc, hn, hi, ?_⟩
  apply signed_scheffe (integrable_correction μ A)
    (fun n => (Integrable.sub (hi n) integrable_p).div_const (τ n)) _ _ _ hneg
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk' : 0 < k := hk
    exact mul_nonneg (add_nonneg (div_nonneg (mul_nonneg hμ hk'.le) (by norm_num))
      (div_pos (b_pos hk') hA).le) (p_pos hk').le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    apply ((hpt k hk).mul_const (p k)).congr'
    filter_upwards with n
    simp only [Pi.sub_apply]
    ring
  · rw [correction_total]
    apply hs.congr'
    filter_upwards with n
    simp only [Pi.sub_apply, integral_div, integral_sub (hi n) integrable_p, total, mass]

/-- Every nonnegative addition of modes with the same integrated
first-order power inherits the spherical L¹ spectrum. -/
theorem of_larger (h : SpectralLimit τ D μ A) (hle : ∀ n k, 0 < k → D n k ≤ E n k)
    (hi : ∀ n, IntegrableOn (fun k => E n k * p k) (Ioi 0))
    (hs : Tendsto (fun n => (total (E n) - mass) / τ n) atTop (𝓝 (powerSlope μ A * mass))) :
    SpectralLimit τ E μ A := by
  refine ⟨h.positive, h.cold, fun n k hk => (h.nonneg n k hk).trans (hle n k hk), hi, ?_⟩
  apply l1_of_ordered (integrable_correction μ A)
    (fun n => (Integrable.sub (h.integrable n) integrable_p).div_const (τ n))
    (fun n => (Integrable.sub (hi n) integrable_p).div_const (τ n)) _ h.l1
  · have hh := hs.sub h.total_limit
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards with n
    simp only [Pi.sub_apply, integral_div, integral_sub (hi n) integrable_p,
      integral_sub (h.integrable n) integrable_p, total, mass]
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (mul_le_mul_of_nonneg_right (hle n k hk) (p_pos hk).le) _) (h.positive n).le

theorem exists_quantile (h : SpectralLimit τ D μ A) (n : ℕ)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) : ∃ x, IsQuantile (D n) u x := by
  have ht : Tendsto (cumulative (D n)) atTop (𝓝 (total (D n))) := by
    apply (intervalIntegral_tendsto_integral_Ioi 0 (h.integrable n) tendsto_id).congr'
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact intervalIntegral.integral_of_le hb.le
  have h₀ : cumulative (D n) 0 = 0 := by simp [cumulative]
  have hm := h.cumulative_mono n
  have hnn : 0 ≤ total (D n) := by
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 0] with x hx using h₀.ge.trans (hm hx.le)
  rcases hnn.eq_or_lt with he | hp
  · refine ⟨1, zero_lt_one, ?_⟩
    rw [← he, mul_zero]
    apply le_antisymm _ (h₀.ge.trans (hm zero_le_one))
    rw [he]
    apply ge_of_tendsto ht
    filter_upwards [eventually_gt_atTop 1] with x hx using hm hx.le
  · have hh := ht.eventually_const_lt (mul_lt_of_lt_one_left hp hu.2)
    obtain ⟨b, hb, hbp⟩ := (hh.and (eventually_gt_atTop 0)).exists
    have hl : cumulative (D n) 0 < u * total (D n) := by rw [h₀]; exact mul_pos hu.1 hp
    have hcont : ContinuousOn (cumulative (D n)) (Icc 0 b) :=
      intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
        ((h.integrable n).mono_set Ioc_subset_Ioi_self))
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Icc hbp.le hcont
      (show u * total (D n) ∈ Icc (cumulative (D n) 0) (cumulative (D n) b)
        from ⟨hl.le, hb.le⟩)
    exact ⟨x, hx.1.lt_of_ne (by rintro rfl; exact hl.ne hx'), hx'⟩

/-- At every pair of fixed positive quantile levels the optimal spectrum
is wider than the RN spectrum for all sufficiently late indices. -/
theorem eventually_wider (h : SpectralLimit τ D μ A) (hr : SpectralLimit τ E 2 1)
    (hμ : μ < 2 / A) {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1)
    (huv : u < v) {X Y U V : ℕ → ℝ} (hx : ∀ n, IsQuantile (D n) u (X n))
    (hy : ∀ n, IsQuantile (D n) v (Y n)) (hu' : ∀ n, IsQuantile (E n) u (U n))
    (hv' : ∀ n, IsQuantile (E n) v (V n)) :
    ∀ᶠ n in atTop, V n / U n < Y n / X n := by
  have e := hr.interquantile_limit hu hv hu' hv'
  rw [widthSlope_RN] at e
  have he := e.eventually_lt (h.interquantile_limit hu hv hx hy)
    (widthSlope_pos hμ (quantile_spec hu).1 (quantile_lt hu hv huv))
  have hp := div_pos (quantile_spec hv).1 (quantile_spec hu).1
  filter_upwards [he] with n hn
  exact (div_lt_div_iff_of_pos_right hp).mp
    ((sub_lt_sub_iff_right 1).mp ((div_lt_div_iff_of_pos_right (h.positive n)).mp hn))

/-- Each fixed quantile nevertheless lies below the corresponding RN value. -/
theorem eventually_lower (h : SpectralLimit τ D μ A) (hr : SpectralLimit τ E 2 1)
    (hμ : 1.91654 ≤ μ) (hμ' : μ ≤ 1.91655) (hA : 0.98203 ≤ A) (hA' : A ≤ 0.98204)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) {X U : ℕ → ℝ}
    (hx : ∀ n, IsQuantile (D n) u (X n)) (hu' : ∀ n, IsQuantile (E n) u (U n)) :
    ∀ᶠ n in atTop, X n < U n := by
  have hlt : quantileSlope μ A (quantile u hu) < quantileSlope 2 1 (quantile u hu) := by
    refine (quantileSlope_bounds hμ hμ' hA hA' (quantile_spec hu).1).2.trans ?_
    norm_num [quantileSlope, delta]
  have he := (h.quantile_limit hu hx).eventually_lt (hr.quantile_limit hu hu') hlt
  filter_upwards [he] with n hn
  exact (div_lt_div_iff_of_pos_right (quantile_spec hu).1).mp
    ((sub_lt_sub_iff_right 1).mp ((div_lt_div_iff_of_pos_right (h.positive n)).mp hn))

/-- Integrating over any fixed positive frequency interval preserves
the strict improvement over the RN sequence. -/
theorem eventually_smaller_band (h : SpectralLimit τ D μ A) (hr : SpectralLimit τ E 2 1)
    (hμ : μ ≤ 1.91655) (hA : 0.98203 ≤ A) (hA1 : A ≤ 1)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∀ᶠ n in atTop, (∫ k in Ioc u v, D n k * p k) < ∫ k in Ioc u v, E n k * p k := by
  have hs : Ioc u v ⊆ Ioi 0 := fun _ h' => hu.trans h'.1
  have hb := h.bands (fun _ => Ioc u v) (fun _ => hs)
  have he := hr.bands (fun _ => Ioc u v) (fun _ => hs)
  have hlt : (∫ k in Ioc u v, correction μ A k * p k) <
      ∫ k in Ioc u v, correction 2 1 k * p k := by
    rw [← intervalIntegral.integral_of_le huv.le, ← intervalIntegral.integral_of_le huv.le]
    have hc : Icc u v ⊆ Ioi 0 := fun _ h' => hu.trans_le h'.1
    have hg (k : ℝ) (hk : 0 < k) : correction μ A k * p k < correction 2 1 k * p k :=
      mul_lt_mul_of_pos_right (sub_pos.mp ((mul_pos (by norm_num) hk).trans
        (band_gap hμ hA hA1 hk))) (p_pos hk)
    exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt huv
      (((correction_continuousOn μ A).mono hc).mul continuous_p.continuousOn)
      (((correction_continuousOn 2 1).mono hc).mul continuous_p.continuousOn)
      (fun _ hk => (hg _ (hs hk)).le) ⟨u, left_mem_Icc.mpr huv.le, hg u hu⟩
  have h₁ := hb.add_const (∫ k in Ioc u v, correction μ A k * p k)
  have h₂ := he.add_const (∫ k in Ioc u v, correction 2 1 k * p k)
  simp only [sub_add_cancel, zero_add] at h₁ h₂
  filter_upwards [h₁.eventually_lt h₂ hlt] with n hn
  exact (sub_lt_sub_iff_right _).mp ((div_lt_div_iff_of_pos_right (h.positive n)).mp hn)

end SpectralLimit

end HawkingRadiation.Spectrum
