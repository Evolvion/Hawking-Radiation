import HawkingRadiation.Quantile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sign of the next change of shape

The second moment gives the coefficient in the logarithmic change of shape.
We prove the required curvature inequality directly from the elementary
strict bounds for sinh and exp, avoiding the partial fraction expansion.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology

namespace HawkingRadiation.Spectrum

/-- After multiplication by a positive factor the difference is
(exp x - 1)² - x² exp x + x (exp x - 1 - x). Both terms are positive. -/
theorem qSecond_mul_lt_qPrime {x : ℝ} (hx : 0 < x) : x * qSecond x < qPrime x := by
  have he := exp_sub_one_pos hx
  have hh : exp (x / 2) ^ 2 = exp x := by rw [sq, ← exp_add, add_halves]
  have h₁ : x * exp (x / 2) < exp x - 1 := by
    have h := Real.self_lt_sinh_iff.mpr (half_pos hx)
    rw [sinh_eq, exp_neg] at h
    have h' := mul_lt_mul_of_pos_right h (exp_pos (x / 2))
    field_simp at h'
    rw [← hh]
    nlinarith
  have h₂ := pow_lt_pow_left₀ h₁ (mul_pos hx (exp_pos (x / 2))).le (n := 2) (by decide)
  rw [mul_pow, hh] at h₂
  have h₃ := mul_pos hx (sub_pos.mpr (Real.add_one_lt_exp hx.ne'))
  unfold qSecond qPrime
  field_simp
  nlinarith

theorem qPrime_div_strictAntiOn :
    StrictAntiOn (fun x => qPrime x / x) (Ioi 0) := by
  have hd {x : ℝ} (hx : 0 < x) := (hasDerivAt_qPrime hx).fun_div (hasDerivAt_id' x) hx.ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun _ hx => (hd hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [interior_Ioi, mem_Ioi] at hx
  rw [(hd hx).deriv]
  exact div_neg_of_neg_of_pos (by linarith [qSecond_mul_lt_qPrime hx]) (by positivity)

def square (x : ℝ) : ℝ := x ^ 2

def meanSquare : ℝ := average square

theorem meanSquare_pos : 0 < meanSquare := by
  have hp : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (fun k => square k * p k) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact mul_nonneg (sq_nonneg _) (p_pos hk).le
  apply div_pos _ mass_pos
  apply (integral_pos_iff_support_of_nonneg_ae hp (integrable_moment 2)).mpr
  rw [Measure.restrict_apply' measurableSet_Ioi,
    inter_eq_self_of_subset_right (show Ioi 0 ⊆ Function.support (fun k => square k * p k)
      from fun _ h => (mul_pos (pow_pos h 2) (p_pos h)).ne')]
  exact isOpen_Ioi.measure_pos volume nonempty_Ioi

private theorem square_cont : Continuous square := continuous_id.pow 2

private theorem square_mono : StrictMonoOn square (Ioi 0) :=
  fun _ hx _ _ h => pow_lt_pow_left₀ h (le_of_lt hx) (by decide)

/-- Quantile response to the centered second moment. -/
def R2 (x : ℝ) : ℝ := momentRatio square x / meanSquare

theorem R2_eq (x : ℝ) :
    R2 x = (∫ k in (0 : ℝ)..x, (1 - k ^ 2 / meanSquare) * p k) / (x * p x) := by
  have he : (fun k => (1 - k ^ 2 / meanSquare) * p k) =
      fun k => ((meanSquare - square k) * p k) / meanSquare := by
    funext k
    have hn := meanSquare_pos.ne'
    unfold square
    field_simp
  rw [he, intervalIntegral.integral_div]
  unfold R2 momentRatio centered meanSquare flux
  ring

theorem R2_pos {x : ℝ} (hx : 0 < x) : 0 < R2 x :=
  div_pos (div_pos (centered_pos square_cont square_mono (integrable_moment 2) hx)
    (flux_pos hx)) meanSquare_pos

/-- At fixed a > 0 the derivative of the residual divided by x strictly
decreases. The residual cannot be nonpositive between two zeros. -/
private theorem square_residual_pos {a : ℝ} (ha : 0 < a) {y x z : ℝ}
    (hy : 0 < y) (hyx : y < x) (hxz : x < z)
    (hy₀ : residual square a y = 0) (hz₀ : residual square a z = 0) :
    0 < residual square a x := by
  let f := residual square a
  let f' (u : ℝ) := -2 * u + a * qPrime u
  have hd (u : ℝ) (hu : 0 < u) : HasDerivAt f (f' u) u := by
    refine ((((hasDerivAt_id' u).pow 2).const_sub (average square)).sub
      (((hasDerivAt_q hu).const_sub 4).const_mul a)).congr_deriv ?_
    unfold f'
    ring
  have hx := hy.trans hyx
  obtain ⟨l, hl, hl'⟩ := exists_hasDerivAt_eq_slope f f' hyx
    (fun _ hu => (hd _ (hy.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => hd _ (hy.trans hu.1))
  obtain ⟨r, hr, hr'⟩ := exists_hasDerivAt_eq_slope f f' hxz
    (fun _ hu => (hd _ (hx.trans_le hu.1)).continuousAt.continuousWithinAt)
    (fun _ hu => hd _ (hx.trans hu.1))
  have hl₀ := hy.trans hl.1
  have hr₀ := hx.trans hr.1
  have hq := qPrime_div_strictAntiOn hl₀ hr₀ (hl.2.trans hr.1)
  have he {t : ℝ} (ht : 0 < t) : f' t / t = -2 + a * (qPrime t / t) := by
    unfold f'
    field_simp
  have hs : f' r / r < f' l / l := by
    rw [he hr₀, he hl₀]
    exact add_lt_add_right (mul_lt_mul_of_pos_left hq ha) _
  by_contra! h
  change f x ≤ 0 at h
  rw [hl', hr', show f y = 0 from hy₀, show f z = 0 from hz₀] at hs
  have h₁ := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr hyx.le)
  have h₂ := div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hxz.le)
  exact hs.not_ge ((div_nonpos_of_nonpos_of_nonneg h₁ hl₀.le).trans (div_nonneg h₂ hr₀.le))

theorem R2_deriv_pos {x : ℝ} (hx : 0 < x) : 0 < deriv R2 x := by
  obtain ⟨y, z, hy, hyx, hxz, hy₀, hz₀⟩ := residual_zeros square_cont (integrable_moment 2) hx
  have ha := div_pos (centered_pos square_cont square_mono (integrable_moment 2) hx)
    (flux_pos hx)
  have hp := square_residual_pos ha hy hyx hxz hy₀ hz₀
  unfold R2
  rw [((hasDerivAt_momentRatio square_cont hx).div_const meanSquare).deriv]
  exact div_pos (div_pos hp hx) meanSquare_pos

theorem R2_strictMonoOn : StrictMonoOn R2 (Ioi 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi 0)
  · exact fun _ hx => ((hasDerivAt_momentRatio square_cont hx).div_const
      meanSquare).continuousAt.continuousWithinAt
  · exact fun _ hx => R2_deriv_pos (interior_subset hx)

/-- Both reference families have positive logarithmic width coefficient. -/
theorem widthLogSlope_pos {κ x y : ℝ} (hκ : 0 < κ) (hx : 0 < x) (hxy : x < y) :
    0 < κ * (R2 y - R2 x) :=
  mul_pos hκ (sub_pos.mpr (R2_strictMonoOn hx (hx.trans hxy) hxy))

end HawkingRadiation.Spectrum
