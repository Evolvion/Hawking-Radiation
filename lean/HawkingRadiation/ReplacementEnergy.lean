import HawkingRadiation.Scattering
import HawkingRadiation.LowerLimit

/-!
# The wall density in a flat limit

Use the energy of the coordinates (k r u, u + k r v) inside a fixed
cut. Its derivative involves 1 - g but no derivative of g. Outside the
cut, return to the physical free energy and use the absolute potential
estimate. No extension of the near-wall speed bound to infinity is used.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {a b k h r t : ℝ}

namespace Wave

variable (w : Wave g k (Ioi t))

def flatEnergy (r : ℝ) : ℝ :=
  (k * r * w.u r) ^ 2 + (w.u r + k * r * w.v r) ^ 2

def drift (r : ℝ) : ℝ :=
  2 * k * (1 - g r) / g r * (w.u r * w.v r + k * r * (w.v r ^ 2 - w.u r ^ 2))

theorem dflatEnergy (hg : Speed g t) (hr : t < r) :
    HasDerivAt w.flatEnergy (w.drift r) r := by
  have hr₀ := hg.radius_pos hr
  have hp := hg.pos hr
  have hd := (hasDerivAt_id' r).const_mul k
  refine ((((hd.fun_mul (w.du hr)).fun_pow 2)).fun_add
    (((w.du hr).fun_add (hd.fun_mul (w.dv hr hr₀))).fun_pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, drift]
  field_simp
  ring

theorem drift_cont (hg : Speed g t) (ha : t < a) : ContinuousOn w.drift (Icc a b) := by
  intro x hx
  have hr := ha.trans_le hx.1
  have hu := (w.du hr).continuousAt
  have hv := (w.dv hr (hg.radius_pos hr)).continuousAt
  have hc := (hg.diff hr).continuousAt
  have hg₀ := (hg.pos hr).ne'
  apply ContinuousAt.continuousWithinAt
  unfold drift
  fun_prop

end Wave

namespace Reflecting

variable {w : Wave g k (Ioi t)}

theorem drift_bound (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hh : 0 < h) (hf : ∀ x ∈ Icc a b, h ≤ g x) (hr : r ∈ Icc a b) :
    |w.drift r| ≤ (2 * k / h * (1 + k * b)) * (1 - g r) := by
  have hr' := ha.trans_le hr.1
  have hr₀ := hg.radius_pos hr'
  have hg₁ := sub_nonneg.mpr (hg.le hr')
  have he := hw.field_le_one hg ha hr.1
  have hp : |w.u r * w.v r| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w.u r + w.v r), sq_nonneg (w.u r - w.v r)]
  have hq : |w.v r ^ 2 - w.u r ^ 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [sq_nonneg (w.u r), sq_nonneg (w.v r)]
  have hg₀ := hg.pos hr'
  rw [Wave.drift, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k * (1 - g r) / g r)]
  rw [show 2 * k / h * (1 + k * b) * (1 - g r) =
    2 * k * (1 - g r) / h * (1 + k * b) by ring]
  refine mul_le_mul (div_le_div_of_nonneg_left (by positivity) hh (hf r hr))
    ((abs_add_le ..).trans (add_le_add hp ?_)) (abs_nonneg _) (by positivity)
  rw [abs_mul, abs_of_pos (mul_pos hk hr₀)]
  exact (mul_le_of_le_one_right (mul_pos hk hr₀).le hq).trans
    (mul_le_mul_of_nonneg_left hr.2 hk.le)

theorem energy_drift (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hab : a ≤ b) (hh : 0 < h) (hf : ∀ x ∈ Icc a b, h ≤ g x) :
    |w.flatEnergy b - ((k * a) ^ 2 + 1)| ≤
      (2 * k / h * (1 + k * b)) * ∫ r in Ioc a b, 1 - g r := by
  have hd := w.drift_cont hg ha (b := b)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := w.flatEnergy)
    (fun _ hx => (w.dflatEnergy hg (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => w.dflatEnergy hg (ha.trans hx.1)) (hd.intervalIntegrable_of_Icc hab)
  rw [intervalIntegral.integral_of_le hab] at he
  have hw₀ : w.flatEnergy a = (k * a) ^ 2 + 1 := by simp [Wave.flatEnergy, hw.1, hw.2]
  have hc : ContinuousOn (fun r => 1 - g r) (Icc a b) :=
    fun _ hx => (continuousAt_const.sub (hg.diff (ha.trans_le hx.1)).continuousAt).continuousWithinAt
  rw [← hw₀, ← he, ← integral_const_mul]
  exact abs_integral_le_integral_abs.trans (setIntegral_mono_on
    (hd.abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    ((hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
    measurableSet_Ioc (fun _ hx => hw.drift_bound hg hk ha hh hf (Ioc_subset_Icc_self hx)))

/-- At the matching cut only the value of the speed at the cut enters. -/
theorem energy_gap (hw : Reflecting w a) (hg : Speed g t) (hk : 0 < k)
    (ha : t < a) (hab : a ≤ b) :
    |k ^ 2 * w.freeEnergy b - w.flatEnergy b| ≤ (2 + 2 * k * b) * (1 - g b) := by
  have hr := ha.trans_le hab
  have h₀ := hg.radius_pos hr
  have he := hw.field_le_one hg ha hab
  have h₁ := hg.le hr
  have h₂ := hg.pos hr
  have hp : |w.u b * w.v b| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (w.u b + w.v b), sq_nonneg (w.u b - w.v b)]
  have hq : w.u b ^ 2 ≤ 1 := by linarith [sq_nonneg (w.v b)]
  have hf : k ^ 2 * w.freeEnergy b - w.flatEnergy b =
      -((1 + g b) * w.u b ^ 2 + 2 * k * b * (w.u b * w.v b)) * (1 - g b) := by
    unfold Wave.freeEnergy Wave.Y Wave.Z Wave.flatEnergy
    field_simp
    ring
  rw [hf, abs_mul, abs_neg, abs_of_nonneg (sub_nonneg.mpr h₁)]
  refine mul_le_mul_of_nonneg_right ((abs_add_le ..).trans (add_le_add ?_ ?_))
    (sub_nonneg.mpr h₁)
  · rw [abs_of_nonneg (by positivity)]
    exact (mul_le_of_le_one_right (by positivity) hq).trans (by linarith)
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * k * b)]
    exact mul_le_of_le_one_right (by positivity) hp

end Reflecting

section Limits

variable {g : ℕ → ℝ → ℝ} {t a : ℕ → ℝ}

/-- The deficit integrated from a moving cut vanishes under pointwise
speed convergence at each strictly positive radius. -/
theorem speed_integral_limit (hg : ∀ n, Speed (g n) (t n)) (ha : ∀ n, t n < a n)
    (hf : ∀ r, 0 < r → Tendsto (fun n => g n r) atTop (𝓝 1)) :
    Tendsto (fun n => ∫ r in Ioc (a n) b, 1 - g n r) atTop (𝓝 0) := by
  let f (n : ℕ) := (Ioc (a n) b).indicator (fun r => 1 - g n r)
  have hs (n : ℕ) : Ioc (a n) b ⊆ Ioc (0 : ℝ) b :=
    fun _ hx => ⟨((hg n).radius_pos (ha n)).trans hx.1, hx.2⟩
  have hm (n : ℕ) : AEStronglyMeasurable (f n) (volume.restrict (Ioc (0 : ℝ) b)) := by
    unfold f
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (hs n)]
    apply ContinuousOn.aestronglyMeasurable _ measurableSet_Ioc
    intro x hx
    exact (continuousAt_const.sub ((hg n).diff ((ha n).trans hx.1)).continuousAt).continuousWithinAt
  have hb₁ (n : ℕ) (r : ℝ) : 0 ≤ f n r ∧ f n r ≤ 1 := by
    by_cases hr : r ∈ Ioc (a n) b
    · have h₀ := (ha n).trans hr.1
      simp only [f, indicator_of_mem hr]
      exact ⟨sub_nonneg.mpr ((hg n).le h₀), by linarith [(hg n).pos h₀]⟩
    · simp [f, hr]
  have hl : ∀ᵐ r ∂volume.restrict (Ioc 0 b), Tendsto (fun n => f n r) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hu := ((hf r hr.1).const_sub 1).abs
    rw [sub_self, abs_zero] at hu
    refine tendsto_const_nhds.squeeze hu (fun n => (hb₁ n r).1) ?_
    intro n
    by_cases hx : r ∈ Ioc (a n) b
    · simpa only [f, indicator_of_mem hx] using le_abs_self (1 - g n r)
    · simpa only [f, indicator_of_notMem hx] using abs_nonneg (1 - g n r)
  have he := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (fun n => Eventually.of_forall fun r => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb₁ n r).1]
      exact (hb₁ n r).2) hl
  simp only [integral_zero] at he
  apply he.congr'
  filter_upwards with n
  unfold f
  rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset (hs n)]

variable {w : ∀ n, Wave (g n) k (Ioi (t n))}
  {P : ∀ n, Solution (g n) k (Ioi (t n))}

theorem reflecting_energy_limit
    (hw : ∀ n, Reflecting (w n) (a n)) (hg : ∀ n, Speed (g n) (t n))
    (hk : 0 < k) (ha : ∀ n, t n < a n) (hz : Tendsto a atTop (𝓝 0))
    (hf : ∀ r, 0 < r → Tendsto (fun n => g n r) atTop (𝓝 1))
    (hh : 0 < h) (hb : 0 < b) (hfloor : ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) b, h ≤ g n r) :
    Tendsto (fun n => k ^ 2 * (w n).freeEnergy b) atTop (𝓝 1) := by
  have he := (((hf b hb).const_sub 1).const_mul (2 + 2 * k * b)).add
    ((speed_integral_limit (b := b) hg ha hf).const_mul (2 * k / h * (1 + k * b)))
  have he' := he.add ((hz.const_mul k).pow 2)
  norm_num at he'
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_const_nhds.squeeze' he' (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [hfloor, hz.eventually_lt_const hb] with n hn hn'
  have h₁ := (hw n).energy_gap (hg n) hk (ha n) hn'.le
  have h₂ := (hw n).energy_drift (hg n) hk (ha n) hn'.le hh hn
  rw [Real.norm_eq_abs]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith [sq_nonneg (k * a n)]

/-- The outgoing free normalization and the reflecting energy identify
the density. The floor need only extend eventually to each fixed radius. -/
theorem density_limit
    (ho : ∀ n, Outgoing (P n)) (hw : ∀ n, Reflecting (w n) (a n))
    (hg : ∀ n, Speed (g n) (t n)) (hk : 0 < k) (ha : ∀ n, t n < a n)
    (hz : Tendsto a atTop (𝓝 0))
    (hf : ∀ r, 0 < r → Tendsto (fun n => g n r) atTop (𝓝 1))
    (hh : 0 < h) (hfloor : ∀ b, 0 < b → ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) b, h ≤ g n r) :
    Tendsto (fun n => (P n).N (a n)) atTop (𝓝 1) := by
  have hp (n : ℕ) := (ho n).N_pos (hg n).start hk (ha n)
  have hl : Tendsto (fun n => log ((P n).N (a n))) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let b := 6 / (k * ε)
    have hb : 0 < b := by unfold b; positivity
    have ht := (reflecting_energy_limit hw hg hk ha hz hf hh hb (hfloor b hb)).log one_ne_zero
    rw [log_one] at ht
    filter_upwards [hz.eventually_lt_const hb, Metric.tendsto_nhds.mp ht (ε/2) (by positivity)]
      with n h₁ h₂
    have ht₀ := (ha n).trans h₁
    have hp₀ : 0 < ((P n).N (a n))⁻¹ / k ^ 2 := div_pos (inv_pos.mpr (hp n)) (pow_pos hk 2)
    have he : Tendsto (w n).freeEnergy atTop (𝓝 (((P n).N (a n))⁻¹ / k ^ 2)) := by
      apply (((ho n).reflecting_energy (hw n) (hg n).start (ha n)).div_const (k ^ 2)).congr'
      filter_upwards with x
      exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hk.ne')
    have he₀ := (w n).positive_of_limit (hg n) hp₀ he ht₀
    have h₃ := ((w n).free_log_bound (hg n) hk hp₀ he ht₀).trans
      (div_le_div_of_nonneg_right ((hg n).tail_bound ht₀) hk.le)
    rw [log_div (inv_pos.mpr (hp n)).ne' (pow_ne_zero 2 hk.ne'), log_inv,
      show 3 / b / k = ε / 2 by unfold b; field_simp; norm_num, abs_le] at h₃
    rw [Real.dist_eq, sub_zero, log_mul (pow_ne_zero 2 hk.ne') he₀.ne', abs_lt] at h₂
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have he := hl.rexp
  rw [Real.exp_zero] at he
  exact he.congr' (Eventually.of_forall fun n => Real.exp_log (hp n))

end Limits

/-- For thermal speeds the optical mass monotonicity propagates a
near-wall floor to each fixed radius as soon as the speed tends to one
there. There is no restriction on matter far beyond that radius. -/
theorem thermal_floor_extend {e : ℕ → Exterior} {t a : ℕ → ℝ} {d : ℝ}
    (ht : ∀ n, 0 < t n) (ha : ∀ n, t n < a n) (hd : 0 < d)
    (hf : ∀ r, 0 < r → Tendsto (fun n => thermal (e n) (t n) r) atTop (𝓝 1))
    (hf₀ : ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) d, h ≤ thermal (e n) (t n) r) :
    ∀ b, 0 < b → ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) b,
      min h (1/2) ≤ thermal (e n) (t n) r := by
  intro b hb
  have he := ((hf b hb).const_sub 1).const_mul b
  rw [sub_self, mul_zero] at he
  filter_upwards [hf₀, he.eventually_lt_const (half_pos hd)] with n hn hm
  intro r hr
  rcases le_total r d with hrd | hdr
  · exact (min_le_left _ _).trans (hn r ⟨hr.1, hrd⟩)
  have ht₀ := ht n
  have hu := (one_lt_div ht₀).mpr ((ha n).trans_le hr.1)
  have hv := div_le_div_of_nonneg_right hr.2 ht₀.le
  have hm' := mul_le_mul_of_nonneg_left ((e n).optical_mass_mono
    (mem_Ici.mpr hu.le) (mem_Ici.mpr (hu.le.trans hv)) hv) ht₀.le
  unfold Exterior.Mg at hm'
  rw [← mul_assoc, mul_div_cancel₀ _ ht₀.ne', ← mul_assoc, mul_div_cancel₀ _ ht₀.ne'] at hm'
  refine (min_le_right _ _).trans ?_
  unfold thermal at hm ⊢
  apply le_of_mul_le_mul_left _ (hd.trans_le hdr)
  linarith

end HawkingRadiation.Transfer
