import HawkingRadiation.SupportIntegrals
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Smoothness of the supporting branch

The implicit theorem applies at the boundary of the rectangle as well.
All differentiability statements on the rectangle are relative to that set.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace HawkingRadiation.Support

variable {l c x : ℝ}

theorem hasDerivAt_R (l c : ℝ) (hx : x ≠ 0) :
    HasDerivAt (fun y => R l y c) (-slope l c x x) x := by
  have h : ContinuousAt (fun y => -slope l c x y) x := by
    unfold slope
    fun_prop (disch := first | exact hx | exact mul_ne_zero hx hx)
  rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field]
  apply (h.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (eventually_ne_nhds hx)] with y hne hy
  have hyx : y ≠ x := hne
  have hr := R_sub l c hx hy
  apply (eq_div_iff (sub_ne_zero.mpr hyx)).mpr
  linarith only [hr]

private theorem real_invertible (f : ℝ →L[ℝ] ℝ) (h : f 1 ≠ 0) : f.IsInvertible := by
  refine ⟨ContinuousLinearEquiv.smulLeft (Units.mk0 (f 1) h), ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  change f 1 * x = f x
  have h₁ := f.map_smul x (1 : ℝ)
  rw [smul_eq_mul, mul_one, smul_eq_mul] at h₁
  exact (mul_comm _ _).trans h₁.symm

/-- The selected root is jointly smooth, including along the edges. -/
theorem contDiffOn_X : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => X p.1 p.2) params := by
  intro p hp
  let f : (ℝ × ℝ) × ℝ → ℝ := fun u => R u.1.1 u.2 u.1.2
  let x := X p.1 p.2
  have hx : 23/10 < x := (X_mem hp.1 hp.2).1
  have hx0 : 0 < x := by linarith
  have hf : ContDiffAt ℝ ∞ f (p,x) := by
    unfold f R
    fun_prop (disch := positivity)
  have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hi : ((fderiv ℝ f (p,x)).comp (ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ)).IsInvertible := by
    apply real_invertible
    have hdf := ((hf.differentiableAt hn).hasFDerivAt.comp x
      (hasFDerivAt_prodMk_right p x)).hasDerivAt
    have he := hdf.unique (hasDerivAt_R p.1 p.2 hx0.ne')
    rw [he]
    linarith only [slope_lower hp.1 hp.2 hx.le hx.le]
  let φ := hf.implicitFunction hn hi
  have hφ : ContDiffAt ℝ ∞ φ p := hf.contDiffAt_implicitFunction hn hi
  have he : φ p = x := hf.implicitFunction_apply_self hn hi
  have ha : ∀ᶠ q in 𝓝 p, 23/10 < φ q :=
    hφ.continuousAt.eventually (lt_mem_nhds (show 23/10 < φ p by rwa [he]))
  have hb : ∀ᶠ q in 𝓝 p, R q.1 (φ q) q.2 = R p.1 x p.2 :=
    hf.eventually_apply_implicitFunction hn hi
  apply hφ.contDiffWithinAt.congr_of_eventuallyEq_of_mem _ hp
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds ha,
    eventually_nhdsWithin_of_eventually_nhds hb] with q hq hqa hqb
  exact (X_unique hq.1 hq.2 hqa.le (hqb.trans (R_X hp.1 hp.2))).symm

theorem contDiffOn_kappa :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => kappa p.1 p.2) params := by
  intro p hp
  have hx := contDiffOn_X p hp
  have hX : 0 < X p.1 p.2 := by linarith [(X_mem hp.1 hp.2).1]
  have hD := D_X_pos hp.1 hp.2
  unfold kappa
  have hn : ContDiffWithinAt ℝ ∞ (fun q => N (X q.1 q.2) q.2 - q.1) params p := by
    unfold N
    fun_prop (disch := positivity)
  have hd : ContDiffWithinAt ℝ ∞ (fun q => D (X q.1 q.2) q.2) params p := by
    unfold D
    fun_prop (disch := positivity)
  exact hn.div hd hD.ne'

/-- The derivative of the first primitive with respect to the supporting
parameter is the negative of the second primitive. The two support
comparisons squeeze the secant, also at the endpoints. -/
theorem hasDerivWithinAt_K_parameter (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hc : 0 ≤ c) :
    HasDerivWithinAt (fun m => K m c) (-G l c) (Icc (59/100 : ℝ) (63/100)) l := by
  rw [hasDerivWithinAt_iff_tendsto_slope, slope_fun_def_field]
  let S := Icc (59/100 : ℝ) (63/100) \ {l}
  have hg : Tendsto (fun m => -G m c) (𝓝[S] l) (𝓝 (-G l c)) :=
    ((continuousOn_G c l hl).mono sdiff_subset).tendsto.neg
  have hb : ∀ᶠ m in 𝓝[S] l,
      min (-G l c) (-G m c) ≤ (K m c-K l c)/(m-l) ∧
      (K m c-K l c)/(m-l) ≤ max (-G l c) (-G m c) := by
    filter_upwards [self_mem_nhdsWithin] with m hm
    have hm' : m ∈ Icc (59/100 : ℝ) (63/100) := hm.1
    have h₁ := K_tangent hl hm' hc
    have h₂ := K_tangent hm' hl hc
    rcases lt_or_gt_of_ne (show m ≠ l from hm.2) with h | h
    · constructor
      · apply le_trans (min_le_right _ _)
        apply (le_div_iff_of_neg (sub_neg.mpr h)).mpr
        linarith only [h₂]
      · apply le_trans _ (le_max_left _ _)
        apply (div_le_iff_of_neg (sub_neg.mpr h)).mpr
        linarith only [h₁]
    · constructor
      · apply le_trans (min_le_left _ _)
        apply (le_div_iff₀ (sub_pos.mpr h)).mpr
        linarith only [h₁]
      · apply le_trans _ (le_max_right _ _)
        apply (div_le_iff₀ (sub_pos.mpr h)).mpr
        linarith only [h₂]
  have h₁ := (tendsto_const_nhds (x := -G l c)).min hg
  have h₂ := (tendsto_const_nhds (x := -G l c)).max hg
  rw [min_self] at h₁
  rw [max_self] at h₂
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ h₂ (hb.mono fun _ h => h.1)
    (hb.mono fun _ h => h.2)

end HawkingRadiation.Support
