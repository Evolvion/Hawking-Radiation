import HawkingRadiation.TraceGlue
import HawkingRadiation.TraceLead

/-! # Convergence without loss of logarithmic transmission at the two ends -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace

variable {x y u v δ A : ℝ} {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}

/-- Two added segments have costs u and v. Cutting the full loss off
at the smaller lead's loss permits dominated convergence at fixed lead. -/
theorem cut_estimate (hx : 0 ≤ x) (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ht : √x ≤ √y + √u + √v) (hd : 0 < δ) :
    (1-2*δ)*x ≤ min x y + (1/δ)*(u+v) := by
  apply (mul_le_mul_iff_right₀ hd).mp
  rw [mul_add,mul_min_of_nonneg _ _ hd.le,← mul_assoc δ (1/δ),mul_one_div_cancel hd.ne',
    one_mul,← min_add_add_right]
  refine le_min ?_ ?_
  · nlinarith only [hu,hv,mul_nonneg (sq_nonneg δ) hx]
  have h₁ := mul_le_mul_of_nonneg_left ht (mul_nonneg hd.le (sqrt_nonneg x))
  have h₂ := mul_nonneg hd.le (sq_nonneg (√x-√y))
  have h₃ := sq_nonneg (δ*√x-√u)
  have h₄ := sq_nonneg (δ*√x-√v)
  nlinarith only [h₁,h₂,h₃,h₄,congrArg (fun z => δ*z) (sq_sqrt hx),
    congrArg (fun z => δ^2*z) (sq_sqrt hx), congrArg (fun z => δ*z) (sq_sqrt hy),
    sq_sqrt hu,sq_sqrt hv]

private theorem cut_limit {p : ℝ → ℝ} (hi : ∀ n, Integrable (f n) μ)
    (hp : Integrable p μ) (hn : ∀ᵐ k ∂μ, ∀ n, 0 ≤ f n k)
    (hc : ∀ᵐ k ∂μ, Tendsto (fun n => f n k) atTop (𝓝 (g k))) :
    Tendsto (fun n => ∫ k, min (p k) (f n k) ∂μ) atTop (𝓝 (∫ k, min (p k) (g k) ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence (fun k => ‖p k‖)
    (fun n => (hp.inf (hi n)).1) hp.norm ?_ ?_
  · intro n
    filter_upwards [hn] with k hk
    rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_le]
    exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans (hk n)),
      (min_le_left _ _).trans (le_abs_self _)⟩
  filter_upwards [hc] with k hk
  exact tendsto_const_nhds.min hk

/-- Only pointwise convergence, the finite trace values and the
composition error are used. In particular no uniform high-frequency
asymptotic for the physical exterior is required. -/
theorem total_limit (hi : ∀ n, Integrable (f n) μ) (hg : Integrable g μ)
    (hn : ∀ᵐ k ∂μ, ∀ n, 0 ≤ f n k)
    (hc : ∀ᵐ k ∂μ, Tendsto (fun n => f n k) atTop (𝓝 (g k)))
    (ha : Tendsto (fun n => ∫ k, f n k ∂μ) atTop (𝓝 A))
    (hcut : ∀ d : ℝ, 0 < d → ∀ n m, n ≤ m →
      (1-2*d)*(∫ k, f n k ∂μ) ≤ (∫ k, min (f n k) (f m k) ∂μ) +
        (1/d)*((∫ k, f m k ∂μ) - ∫ k, f n k ∂μ)) :
    (∫ k, g k ∂μ) = A := by
  apply le_antisymm
  · have hh := cut_limit hi hg hn hc
    simp only [min_self] at hh
    exact le_of_tendsto_of_tendsto hh ha (.of_forall fun n =>
      integral_mono (hg.inf (hi n)) (hi n) (fun _ => min_le_right _ _))
  have hstep (d : ℝ) (hd : 0 < d) (n : ℕ) :
      (1-2*d)*(∫ k, f n k ∂μ) ≤ (∫ k, g k ∂μ) + (1/d)*(A - ∫ k, f n k ∂μ) := by
    refine le_trans (ge_of_tendsto ((cut_limit hi (hi n) hn hc).add
      ((ha.sub_const (∫ k, f n k ∂μ)).const_mul (1/d))) ?_) ?_
    · filter_upwards [eventually_ge_atTop n] with m hm using hcut d hd n m hm
    exact add_le_add_left (integral_mono ((hi n).inf hg) hg (fun _ => min_le_right _ _)) _
  have hstep' (d : ℝ) (hd : 0 < d) : (1-2*d)*A ≤ ∫ k, g k ∂μ := by
    have hh := le_of_tendsto_of_tendsto (ha.const_mul (1-2*d))
      (((ha.const_sub A).const_mul (1/d)).const_add (∫ k, g k ∂μ)) (.of_forall (hstep d hd))
    simpa using hh
  have hh : Tendsto (fun d : ℝ => (1-2*d)*A) (𝓝[>] 0) (𝓝 A) := by
    have hid : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using ((hid.const_mul (2:ℝ)).const_sub 1).mul_const A
  exact le_of_tendsto hh (eventually_mem_nhdsWithin.mono hstep')

end HawkingRadiation.Uniform.Trace
