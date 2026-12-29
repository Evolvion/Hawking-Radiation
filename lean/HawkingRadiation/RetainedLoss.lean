import HawkingRadiation.OpticalLimit

/-! # The retained one-switch cost

The cosine-deficit estimate formalized here can be obtained from the
backward row of the incoming transfer in AdjointLoss. The argument
derives the complete Planck-averaged lower cost by two applications
of Fatou comparison, without a uniform majorant on the moving profiles.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

def weight (k : ℝ) := 15 * Spectrum.p k / π ^ 4

theorem weight_pos {k : ℝ} (hk : 0 < k) : 0 < weight k :=
  div_pos (mul_pos (by norm_num) (Spectrum.p_pos hk)) (by positivity)

theorem weight_unit : (∫ k in Ioi 0, weight k) = 1 := by
  unfold weight
  rw [integral_div, integral_const_mul, ← Spectrum.mass, planck_mass]
  field_simp

theorem weight_first : (∫ k in Ioi 0, k * weight k) = Spectrum.mean := by
  have he (k : ℝ) : k * weight k = (k * Spectrum.p k)/Spectrum.mass := by
    rw [weight, planck_mass]
    ring
  simp_rw [he]
  rw [integral_div]
  rfl

theorem weight_second : (∫ k in Ioi 0, k ^ 2 * weight k) = Spectrum.meanSquare := by
  have he (k : ℝ) : k ^ 2 * weight k = (k ^ 2 * Spectrum.p k)/Spectrum.mass := by
    rw [weight, planck_mass]
    ring
  simp_rw [he]
  rw [integral_div]
  rfl

namespace Throat

variable {e : ℕ → Exterior} {t d : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {A k : ℝ}

def retained (e : Exterior) (t : ℝ) (R : ℝ → ℝ) (ε k s : ℝ) :=
  max (1 - cos (2*k*s) - ε) 0 * (e.g (R s) / t^2)

theorem integrable_kernel (hk : 0 < k) :
    IntegrableOn (fun s => (1 - cos (2*k*s)) * W s) (Ioi 0) := by
  by_contra hn
  have hg := loss_eq hk
  rw [loss, integral_undef hn, mul_zero] at hg
  exact (mul_pos (by positivity) (Spectrum.b_pos hk)).ne hg

theorem Match.frequency_floor (h : Match e t d R A) {B : ℝ} (hB : 0 < B) (hAB : A ≤ B)
    (hk : 0 < k)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hi : ∀ n, IntegrableOn (retained (e n) (t n) (R n) (ε n) k) (Ioi 0)) :
    Lower (fun n => (∫ s in Ioi 0, retained (e n) (t n) (R n) (ε n) k s) *
      (2 / d n^3)) (loss k / B) := by
  let f (s : ℝ) := (1-cos (2*k*s))*W s/B
  have hf : IntegrableOn f (Ioi 0) := (integrable_kernel hk).div_const _
  have hp (n : ℕ) : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))]
      retained (e n) (t n) (R n) (ε n) k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 ≤ s := le_of_lt hs
    have hr := ((h.orbit n s hs').region s (right_mem_Icc.mpr hs')).1.le
    exact mul_nonneg (le_max_right _ _) (div_nonneg ((e n).g_nonneg hr) (sq_nonneg _))
  have hl : ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), Lower
      (fun n => retained (e n) (t n) (R n) (ε n) k s) (f s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hcos := sub_nonneg.mpr (cos_le_one (2*k*s))
    rcases hcos.eq_or_lt with hz | hz
    · have hzero : f s = 0 := by unfold f; rw [← hz, zero_mul, zero_div]
      rw [hzero]
      apply Lower.constant
      refine Eventually.of_forall fun n => ?_
      have hs' : 0 ≤ s := le_of_lt hs
      have hr := ((h.orbit n s hs').region s (right_mem_Icc.mpr hs')).1.le
      exact mul_nonneg (le_max_right _ _) (div_nonneg ((e n).g_nonneg hr) (sq_nonneg _))
    · have hfac := (he.const_sub (1 - cos (2*k*s))).max (tendsto_const_nhds (x := (0:ℝ)))
      rw [sub_zero, max_eq_left hz.le] at hfac
      have he' := (h.density_floor hB hAB hs).mul_tendsto hfac hz
      simpa only [retained, f, mul_div_assoc, mul_comm (max _ _),
        mul_comm (1-cos (2*k*s))] using he'
  have hg := Lower.integral hf hi hp hl
  have ht : Tendsto (fun n => 2 / d n^3) atTop (𝓝 2) := by
    simpa [Pi.div_def] using
      (tendsto_const_nhds (x := (2:ℝ))).div (h.radius.pow 3) (by norm_num)
  have heq : (∫ s in Ioi 0, f s) * 2 = loss k / B := by
    unfold f loss
    rw [integral_div]
    ring
  rw [← heq]
  exact hg.mul_tendsto ht (by norm_num)

theorem Match.frequency_cost (h : Match e t d R A) (hA : 0 < A) (hk : 0 < k)
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0))
    (hi : ∀ n, IntegrableOn (retained (e n) (t n) (R n) (ε n) k) (Ioi 0)) :
    Lower (fun n => (∫ s in Ioi 0, retained (e n) (t n) (R n) (ε n) k s) *
      (2 / d n^3)) (loss k / A) :=
  h.frequency_floor hA le_rfl hk he hi

/-- The part of the transfer loss retained in a frequency exhaustion,
already divided by t. Only a fixed-frequency eventual estimate is used. -/
structure Retention (e : ℕ → Exterior) (t d : ℕ → ℝ) (R : ℕ → ℝ → ℝ)
    (L : ℕ → ℝ → ℝ) : Prop where
  nonneg : ∀ n k, 0 < k → 0 ≤ L n k
  integrable : ∀ n, IntegrableOn (fun k => L n k * weight k) (Ioi 0)
  pair : ∀ k, 0 < k → ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    (∀ n, IntegrableOn (retained (e n) (t n) (R n) (ε n) k) (Ioi 0)) ∧
    ∀ᶠ n in atTop, (∫ s in Ioi 0, retained (e n) (t n) (R n) (ε n) k s) *
      (2 / d n ^ 3) ≤ L n k

/-- The integrated lower limit H/A, with H evaluated, not assumed. -/
theorem Match.throat_cost (h : Match e t d R A) (hA : 0 < A)
    {L : ℕ → ℝ → ℝ} (hL : Retention e t d R L) :
    Lower (fun n => ∫ k in Ioi 0, L n k * weight k)
      ((12*π - 2*Support.seriesMoment) / A) := by
  let F (k : ℝ) := loss k * weight k
  have hi : IntegrableOn F (Ioi 0) := by
    by_contra hn
    have hu := integral_undef hn
    have he : (∫ k in Ioi 0, F k) = 12*π-2*Support.seriesMoment := average_loss
    have hpos : 0 < 12*π-2*Support.seriesMoment := by
      linarith [Support.seriesMoment_bounds.2, pi_gt_d4]
    exact hpos.ne (hu.symm.trans he)
  have he : (∫ k in Ioi 0, F k / A) = (12*π-2*Support.seriesMoment)/A := by
    rw [integral_div]
    exact congrArg (· / A) average_loss
  rw [← he]
  refine Lower.integral (hi.div_const _) hL.integrable ?_ ?_
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact mul_nonneg (hL.nonneg n k hk) (weight_pos hk).le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    obtain ⟨ε, heps, hi', hp⟩ := hL.pair k hk
    have hh := ((h.frequency_cost hA hk heps hi').mono hp).mul_nonneg (weight_pos hk).le
    rw [div_mul_eq_mul_div] at hh
    exact hh

end Throat
end HawkingRadiation
