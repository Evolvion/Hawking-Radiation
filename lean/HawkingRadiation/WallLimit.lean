import HawkingRadiation.WallIntegral
import HawkingRadiation.ScatteringFlat

/-! # The exterior contribution at fixed frequency

The moving lower limit is treated by extending the energy integrand
by zero. Combining its limit with the exact reciprocal density identity
gives the first-order correction, including its sign and normalization.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer.Schwarzschild

theorem flat_scaled {k : ℝ} (hk : 0 < k) :
    (∫ r in Ioi (0 : ℝ), 3 * (1 - sinc (k*r)^2) / r^2) = π*k := by
  let f (u : ℝ) := 3 * (1 - sinc u^2) / u^2
  have he := integral_comp_mul_left_Ioi' f 0 hk
  rw [mul_zero, smul_eq_mul, show (∫ u in Ioi 0, f u) = π from Flat.integral_flat] at he
  rw [← he, mul_comm _ k, ← mul_assoc, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  have hr₀ : 0 < r := hr
  unfold f
  field_simp

theorem costIntegral_limit {a m : ℕ → ℝ} {k : ℝ}
    (w : ∀ n, Wave (schwarzschild (m n)) k (Ioi (m n)))
    (hw : ∀ n, Reflecting (w n) (a n)) (hm : ∀ n, 0 ≤ m n)
    (ha : ∀ n, m n < a n) (hs : ∀ n, 4*m n ≤ 3*a n)
    (ht : Tendsto a atTop (𝓝 0)) (hk : 0 < k) :
    Tendsto (fun n => costIntegral (w n) (a n)) atTop (𝓝 (π*k)) := by
  let F (n : ℕ) := (Ioi (a n)).indicator (weight (w n))
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    ((integrable_indicator_iff measurableSet_Ioi).mpr
      (weight_integrable (hw n) (hm n) (ha n) (hs n) hk)).integrableOn
  have he (n : ℕ) : (∫ r in Ioi 0, F n r) = costIntegral (w n) (a n) := by
    unfold F costIntegral
    rw [setIntegral_indicator measurableSet_Ioi,
        inter_eq_right.mpr (Ioi_subset_Ioi ((hm n).trans (ha n).le))]
  simp_rw [← he]
  rw [← flat_scaled hk]
  refine tendsto_integral_of_dominated_convergence (majorant k)
    (fun n => (hi n).aestronglyMeasurable) (majorant_integrable k) ?_ ?_
  · intro n
    filter_upwards with r
    unfold F
    by_cases hr : r ∈ Ioi (a n)
    · rw [indicator_of_mem hr, Real.norm_eq_abs,
        abs_of_nonneg (weight_nonneg _ (hw n) (hm n) (ha n) (hs n) (le_of_lt hr))]
      exact weight_bound (hw n) (hm n) (ha n) (hs n) hk (le_of_lt hr)
    · rw [indicator_of_notMem hr, norm_zero]
      unfold majorant
      positivity
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hu := flat_limit w hw hm ha hs ht hk (show 0 < r from hr)
    have hm₀ : Tendsto m atTop (𝓝 0) := tendsto_const_nhds.squeeze' ht
      (Eventually.of_forall hm) (Eventually.of_forall fun n => (ha n).le)
    have hx := ((((hm₀.const_mul 4).div_const r).const_sub 3).mul
      ((hu.pow 2).const_sub 1)).div_const (r^2)
    rw [mul_zero, zero_div, sub_zero] at hx
    apply hx.congr'
    filter_upwards [ht.eventually_lt_const (show 0 < r from hr)] with n hn
    exact (indicator_of_mem (show r ∈ Ioi (a n) from hn) (weight (w n))).symm


theorem density_identity {m t M a k : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}
    {ψ : Solution (schwarzschild m) k (Ioi m)}
    (hw : Reflecting w a) (ho : Outgoing ψ) (hm : 0 ≤ m) (ha : m < a)
    (hs : 4*m ≤ 3*a) (hk : 0 < k) (ht : 0 < t) (he : m = t*M) :
    (ψ.N a - 1)/t = ψ.N a * (M * costIntegral w a - k^2*(a^2/t)) := by
  have hp := ho.N_pos hm hk ha
  have hi := inverse_density w hw ho hm hk ha hs
  have heq : 1 = ψ.N a * (1 + (k*a)^2 - (t*M) * costIntegral w a) := by
    rw [← he, costIntegral, ← hi, mul_inv_cancel₀ hp.ne']
  field_simp
  linarith only [heq]

theorem density_limit {a m M t : ℕ → ℝ} {k μ : ℝ}
    (w : ∀ n, Wave (schwarzschild (m n)) k (Ioi (m n)))
    (ψ : ∀ n, Solution (schwarzschild (m n)) k (Ioi (m n)))
    (hw : ∀ n, Reflecting (w n) (a n)) (ho : ∀ n, Outgoing (ψ n))
    (hm : ∀ n, 0 ≤ m n) (ha : ∀ n, m n < a n) (hs : ∀ n, 4*m n ≤ 3*a n)
    (ht : ∀ n, 0 < t n) (he : ∀ n, m n = t n * M n)
    (ha₀ : Tendsto a atTop (𝓝 0)) (hM : Tendsto M atTop (𝓝 μ))
    (hr : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0)) (hk : 0 < k) :
    Tendsto (fun n => ((ψ n).N (a n) - 1)/t n) atTop (𝓝 (μ*(π*k))) := by
  have hi := costIntegral_limit w hw hm ha hs ha₀ hk
  have hm₀ : Tendsto m atTop (𝓝 0) := tendsto_const_nhds.squeeze' ha₀
    (Eventually.of_forall hm) (Eventually.of_forall fun n => (ha n).le)
  have hn : Tendsto (fun n => (ψ n).N (a n)) atTop (𝓝 1) := by
    have hu := (((ha₀.const_mul k).pow 2).const_add 1).sub (hm₀.mul hi)
    norm_num only [mul_zero, zero_pow, Nat.ofNat_pos, ne_eq, not_false_eq_true,
      add_zero, zero_mul, sub_zero] at hu
    have hf := hu.inv₀ (by norm_num)
    rw [inv_one] at hf
    apply hf.congr'
    filter_upwards with n
    simpa only [inv_inv, costIntegral] using
      (congrArg Inv.inv (inverse_density _ (hw n) (ho n) (hm n) hk (ha n) (hs n))).symm
  have h := hn.mul ((hM.mul hi).sub (hr.const_mul (k^2)))
  rw [mul_zero, sub_zero, one_mul] at h
  exact h.congr' (Eventually.of_forall fun n =>
    (density_identity (hw n) (ho n) (hm n) (ha n) (hs n) hk (ht n) (he n)).symm)

end HawkingRadiation.Transfer.Schwarzschild
