import HawkingRadiation.WallLimit
import HawkingRadiation.Optimum

/-! # The Planck-averaged Schwarzschild wall

Here M is the doubled mass in horizon units and a is the cut in
thermal units. The hypotheses allow a to move as temperature decreases.
We require measurability in frequency. All bounds for integration
and the limiting value follow from the two wave solutions.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

theorem weight_moment (j : ℕ) : IntegrableOn (fun k => k^j * weight k) (Ioi 0) := by
  have he : (fun k => k^j * weight k) =
      fun k => (15 / π^4) * (k^j * Spectrum.p k) := by
    funext k
    unfold weight
    ring
  rw [he]
  exact (Spectrum.integrable_moment j).const_mul _

theorem weight_integrable : IntegrableOn weight (Ioi 0) := by simpa using weight_moment 0

namespace Transfer

structure WallSolution (m a k N : ℝ) where
  w : Wave (schwarzschild m) k (Ioi m)
  ψ : Solution (schwarzschild m) k (Ioi m)
  reflecting : Reflecting w a
  outgoing : Outgoing ψ
  density : ψ.N a = N

structure Wall (t a M : ℕ → ℝ) (N : ℕ → ℝ → ℝ) (μ : ℝ) : Prop where
  scale : ∀ n, 0 < t n
  mass : ∀ n, 0 < M n
  gap : ∀ n, 6 * (t n * M n) ≤ a n
  radius : Tendsto a atTop (𝓝 0)
  small : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0)
  limit : Tendsto M atTop (𝓝 μ)
  solutions : ∀ n k, 0 < k → Nonempty (WallSolution (t n * M n) (a n) k (N n k))
  measurable : ∀ n, AEStronglyMeasurable (N n) (volume.restrict (Ioi 0))

namespace Wall

open Schwarzschild

variable {t a M : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {μ k : ℝ} (h : Wall t a M N μ)

include h

theorem m_pos (n : ℕ) : 0 < t n * M n := mul_pos (h.scale n) (h.mass n)
theorem inside (n : ℕ) : t n * M n < a n := by linarith [h.m_pos n, h.gap n]
theorem cut (n : ℕ) : 4 * (t n * M n) ≤ 3*a n := by linarith [h.m_pos n, h.gap n]

theorem density_mem (n : ℕ) (hk : 0 < k) : N n k ∈ Ioc (0:ℝ) 2 := by
  obtain ⟨sol⟩ := h.solutions n k hk
  rw [← sol.density]
  exact ⟨sol.outgoing.N_pos (h.m_pos n).le hk (h.inside n),
    density_le_two sol.reflecting sol.outgoing (h.m_pos n).le (h.inside n) (h.gap n) hk⟩

theorem pointwise (hk : 0 < k) :
    Tendsto (fun n => (N n k - 1)/t n) atTop (𝓝 (μ*(π*k))) := by
  let s := fun n => Classical.choice (h.solutions n k hk)
  have he := density_limit (fun n => (s n).w) (fun n => (s n).ψ)
    (fun n => (s n).reflecting) (fun n => (s n).outgoing)
    (fun n => (h.m_pos n).le) h.inside h.cut h.scale (fun _ => rfl)
    h.radius h.limit h.small hk
  simpa only [WallSolution.density] using he

theorem integrable (n : ℕ) :
    IntegrableOn (fun k => N n k * HawkingRadiation.weight k) (Ioi 0) := by
  refine Integrable.mono' (HawkingRadiation.weight_integrable.const_mul 2)
    ((h.measurable n).mul HawkingRadiation.weight_integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hw := weight_pos hk
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (h.density_mem n hk).1 hw)]
  exact mul_le_mul_of_nonneg_right (h.density_mem n hk).2 hw.le


def bound (B k : ℝ) :=
  2 * (B * ((16*k^2 + 3) * (π/2)) + k^2) * HawkingRadiation.weight k

omit h in
theorem bound_integrable (B : ℝ) : IntegrableOn (bound B) (Ioi 0) := by
  have he : bound B = fun k => (16*B*π+2) * (k^2 * HawkingRadiation.weight k) +
      (3*B*π) * HawkingRadiation.weight k := by
    funext k
    unfold bound
    ring
  rw [he]
  exact ((weight_moment 2).const_mul _).add (HawkingRadiation.weight_integrable.const_mul _)

theorem control {n : ℕ} (hk : 0 < k) (hM : M n ≤ μ+1) (ha : a n ^ 2/t n ≤ 1) :
    ‖(N n k - 1)/t n * HawkingRadiation.weight k‖ ≤ bound (μ+1) k := by
  obtain ⟨sol⟩ := h.solutions n k hk
  have hp := h.density_mem n hk
  have hx := costIntegral_mem sol.reflecting (h.m_pos n).le (h.inside n) (h.cut n) hk
  have ht := h.scale n
  have he := density_identity sol.reflecting sol.outgoing (h.m_pos n).le (h.inside n)
    (h.cut n) hk ht (M := M n) rfl
  rw [sol.density] at he
  rw [bound, Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos hk), he, abs_mul, abs_of_pos hp.1]
  refine mul_le_mul_of_nonneg_right (mul_le_mul hp.2 ?_ (abs_nonneg _) (by norm_num))
    (weight_pos hk).le
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (h.mass n).le hx.1)]
    exact mul_le_mul hM hx.2 hx.1 ((h.mass n).le.trans hM)
  · rw [abs_of_nonneg (by positivity : 0 ≤ k^2 * (a n ^ 2 / t n))]
    exact mul_le_of_le_one_right (sq_nonneg _) ha

theorem domination :
    ∀ᶠ n in atTop, ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)),
      ‖(N n k - 1)/t n * HawkingRadiation.weight k‖ ≤ bound (μ+1) k := by
  filter_upwards [h.limit.eventually_lt_const (show μ < μ+1 by linarith),
    h.small.eventually_lt_const zero_lt_one] with n hn hn'
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  exact h.control hk hn.le hn'.le

theorem correction_integrable (n : ℕ) :
    IntegrableOn (fun k => (N n k - 1)/t n * HawkingRadiation.weight k) (Ioi 0) := by
  have he (k : ℝ) : (N n k - 1)/t n * HawkingRadiation.weight k =
      (N n k * HawkingRadiation.weight k - HawkingRadiation.weight k)/t n := by ring
  simp_rw [he]
  exact ((h.integrable n).sub HawkingRadiation.weight_integrable).div_const _

theorem cost :
    Tendsto (fun n => ((∫ k in Ioi 0, N n k * HawkingRadiation.weight k) - 1) / t n)
      atTop (𝓝 (Support.seriesMoment * μ)) := by
  let f (k : ℝ) := μ * (π*k) * HawkingRadiation.weight k
  have he : (∫ k in Ioi 0, f k) = Support.seriesMoment * μ := by
    have hu (k : ℝ) : f k = (μ*π)*(k * HawkingRadiation.weight k) := by unfold f; ring
    simp_rw [hu]
    rw [integral_const_mul, weight_first, moment_eq]
    ring
  have hv : Tendsto (fun n => ∫ k in Ioi 0, (N n k - 1)/t n * HawkingRadiation.weight k)
      atTop (𝓝 (∫ k in Ioi 0, f k)) := by
    refine tendsto_integral_filter_of_dominated_convergence (bound (μ+1))
      (Eventually.of_forall fun n => (h.correction_integrable n).aestronglyMeasurable)
      h.domination (bound_integrable _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact (h.pointwise hk).mul_const _
  rw [he] at hv
  apply hv.congr'
  filter_upwards with n
  have hu (k : ℝ) : (N n k - 1)/t n * HawkingRadiation.weight k =
      (N n k * HawkingRadiation.weight k - HawkingRadiation.weight k)/t n := by ring
  simp_rw [hu]
  rw [integral_div, integral_sub (h.integrable n) HawkingRadiation.weight_integrable, weight_unit]


/-- The convergence is strong enough for arbitrary moving frequency bands. -/
theorem weighted_L1 :
    Tendsto (fun n => ∫ k in Ioi 0,
      |(N n k - 1)/t n - μ*(π*k)| * HawkingRadiation.weight k) atTop (𝓝 0) := by
  let f (k : ℝ) := μ * (π*k) * HawkingRadiation.weight k
  let F (n : ℕ) (k : ℝ) := (N n k - 1)/t n * HawkingRadiation.weight k
  have hi : IntegrableOn f (Ioi 0) := by
    have hu : f = fun k => (μ*π)*(k^1 * HawkingRadiation.weight k) := by
      funext k
      unfold f
      ring
    rw [hu]
    exact (weight_moment 1).const_mul _
  have hv : Tendsto (fun n => ∫ k in Ioi 0, |F n k - f k|) atTop
      (𝓝 (∫ _k in Ioi (0 : ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => bound (μ+1) k + |f k|)
      (Eventually.of_forall fun n => ((h.correction_integrable n).sub hi).abs.aestronglyMeasurable)
      ?_ ((bound_integrable _).add hi.abs) ?_
    · filter_upwards [h.domination] with n hn
      filter_upwards [hn] with k hk
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add (by simpa only [Real.norm_eq_abs, F] using hk) le_rfl)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have ht : Tendsto (fun n => F n k) atTop (𝓝 (f k)) := (h.pointwise hk).mul_const _
      simpa only [sub_self, abs_zero] using (ht.sub_const (f k)).abs
  rw [integral_zero] at hv
  apply hv.congr'
  filter_upwards with n
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k hk
  dsimp only [F, f]
  rw [← sub_mul, abs_mul, abs_of_pos (weight_pos hk)]

end Wall
end Transfer
end HawkingRadiation
