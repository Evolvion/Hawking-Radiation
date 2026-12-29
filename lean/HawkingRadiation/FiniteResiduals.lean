import HawkingRadiation.Coefficients
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
The common residual moment is an ordinary absolutely convergent integral.
A uniform cubic tail bound also suffices to take the limit when both the
frequency and the geometry vary.
-/
noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology
namespace HawkingRadiation.Finite

/-- Subtract the first two tails at each end. -/
def remainder (Hp Hm : ℝ → ℝ) (μ A b ν s : ℝ) :=
  Hp s + Hm s - (cPlus μ+cMinus A)/s - (bPlus μ ν+bMinus A b)/s^2

private lemma moment_majorant {s r C : ℝ} (hs : 0 < s) (hr : |r| ≤ C/s^3) :
    ‖s*r‖ ≤ C*s^(-2:ℝ) := by
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hs, Real.rpow_neg hs.le, Real.rpow_two]
  exact (mul_le_mul_of_nonneg_left hr hs.le).trans_eq (by field_simp)

theorem integrable_residual {Hp Hm : ℝ → ℝ} {μ A b ν C : ℝ}
    (hp : Measurable Hp) (hm : Measurable Hm)
    (hC : ∀ s > 1, |remainder Hp Hm μ A b ν s| ≤ C/s^3) :
    IntegrableOn (residual Hp Hm μ A b ν) (Ioi 1) := by
  have ht := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul C
  apply ht.mono' (Measurable.aestronglyMeasurable (by unfold residual; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact moment_majorant (zero_lt_one.trans hs) (hC s hs)

private lemma sine_at_positive {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (r : ℝ) :
    sin (2*w*s)*r/w = 2*s*r*sinc (2*w*s) := by
  rw [sinc_of_ne_zero (by positivity)]
  field_simp

/-- Abstract residual transform at fixed scaled frequency. Here R is the
unweighted residual in the sine integral and w tends to zero from above. -/
theorem tendsto_sine_residual {R : ℝ → ℝ → ℝ} {R₀ : ℝ → ℝ} {C : ℝ}
    (hR : ∀ᶠ w in 𝓝[>] (0:ℝ), Measurable (R w))
    (hC : ∀ᶠ w in 𝓝[>] (0:ℝ), ∀ s > 1, |R w s| ≤ C/s^3)
    (hlim : ∀ s > 1, Tendsto (fun w => R w s) (𝓝[>] 0) (𝓝 (R₀ s))) :
    Tendsto (fun w => (∫ s in Ioi 1, sin (2*w*s)*R w s)/w)
      (𝓝[>] 0) (𝓝 (2*∫ s in Ioi 1, s*R₀ s)) := by
  have h : Tendsto (fun w => ∫ s in Ioi 1, 2*s*R w s*sinc (2*w*s))
      (𝓝[>] (0:ℝ)) (𝓝 (∫ s in Ioi 1, 2*(s*R₀ s))) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun s => 2*(C*s^(-2:ℝ)))
    · filter_upwards [hR] with w hw
      apply Measurable.aestronglyMeasurable
      have hm : Measurable sinc := continuous_sinc.measurable
      fun_prop
    · filter_upwards [hC] with w hw
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_mul, mul_assoc (2:ℝ) s, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
      have hm := moment_majorant (zero_lt_one.trans hs) (hw s hs)
      have hd : ‖sinc (2*w*s)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact abs_sinc_le_one _
      exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans
        (by rw [mul_one]; exact mul_le_mul_of_nonneg_left hm (by norm_num))
    · exact ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
        (by norm_num : (0:ℝ) < 1)).const_mul C).const_mul 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hw : Tendsto (fun w : ℝ => sinc (2*w*s)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun w : ℝ => sinc (2*w*s)) := by fun_prop
        simpa using hc.continuousWithinAt (x := 0) (s := Ioi 0) |>.tendsto
      simpa only [mul_one, mul_assoc] using ((hlim s hs).const_mul (2*s)).mul hw
  rw [integral_const_mul] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with w hw
  rw [← integral_div]
  exact setIntegral_congr_fun measurableSet_Ioi
    (fun s hs => (sine_at_positive hw (zero_lt_one.trans hs) _).symm)

end HawkingRadiation.Finite
