import HawkingRadiation.DensityMoment
import HawkingRadiation.PositiveKernel

/-! # From the weighted deficit to the true inner power

Only the reference profile needs pointwise upper bounds. The two
powers may have different lower endpoints. Their portions before
the common optical interval enter as a single signed error.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

open Support

def ratio (e : Exterior) := alpha (reference e.τ)/alpha e
def scaleLog (t : ℝ) := 1+log (1/t)
def leading (e : Exterior) (t : ℝ) := t*(12*π-2*seriesMoment)/alpha e

theorem leading_identity (e : Exterior) (t J : ℝ) :
    (ratio e-1)*J - t*(12*π-2*seriesMoment)*(1/alpha e-1/alpha (reference e.τ)) =
      (ratio e-1)*(J-leading (reference e.τ) t) := by
  have ha := alpha_pos e
  have hb := alpha_pos (reference e.τ)
  unfold ratio leading
  field_simp

variable {e : ℕ → Exterior} {t I J s₀ : ℕ → ℝ} {h g : ℕ → ℝ → ℝ} {ρ C : ℝ}

structure Window (e : ℕ → Exterior) (t I J s₀ : ℕ → ℝ) (h g : ℕ → ℝ → ℝ)
    (ρ C : ℝ) : Prop where
  scale : ∀ n, (e n).τ = 4*π*t n
  constant : 0 ≤ C
  start : ∀ᶠ n in atTop, t n ≤ s₀ n ∧ s₀ n ≤ 1
  candidate : ∀ᶠ n in atTop, Profile (s₀ n) ρ (h n)
  referenceProfile : ∀ᶠ n in atTop, Profile (s₀ n) ρ (g n)
  tails : ∀ᶠ n in atTop, (∀ s ≥ s₀ n, tail (g n) s ≤ C*t n/s) ∧
    (∀ s > s₀ n, g n s ≤ C*t n/s^2)
  rate : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0)
  first : ∀ᶠ n in atTop, |J n-leading (reference (e n).τ) (t n)| ≤
    C*(t n)^2 * scaleLog (t n)
  common : Tendsto (fun n => (I n - power (s₀ n) phaseMean (h n) -
    ratio (e n)*(J n - power (s₀ n) phaseMean (g n)))/(t n)^2) atTop (𝓝 0)

namespace Window
variable (w : Window e t I J s₀ h g ρ C)
include w

theorem ratio_le : ∀ᶠ n in atTop, ratio (e n) ∈ Icc (0:ℝ) 2 := by
  filter_upwards [w.start, w.rate.eventually_lt_const zero_lt_one] with n hn hr
  have ht := scale_pos w.scale n
  have hl : 1 ≤ scaleLog (t n) := le_add_of_nonneg_right
    (log_nonneg ((one_le_div ht).mpr (hn.1.trans hn.2)))
  have hb := (le_mul_of_one_le_right (abs_nonneg _) hl).trans hr.le
  exact ⟨(div_pos (alpha_pos _) (alpha_pos _)).le,by linarith [(le_abs_self _).trans hb]⟩

theorem moment_limit :
    Tendsto (fun n => |ratio (e n)-1| * moment (s₀ n) (g n)/(t n)^2) atTop (𝓝 0) := by
  have hu := w.rate.const_mul (C^2)
  rw [mul_zero] at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [w.referenceProfile] with n hn
    exact div_nonneg (mul_nonneg (abs_nonneg _) hn.moment_nonneg) (sq_nonneg _)
  filter_upwards [w.referenceProfile,w.tails,w.start] with n hg ht hs
  have hp := scale_pos w.scale n
  have he := moment_bound hg hp hs.1 hs.2 w.constant ht.1 ht.2
  rw [div_le_iff₀ (pow_pos hp _)]
  unfold scaleLog
  linarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (ratio (e n)-1))]

theorem leading_limit :
    Tendsto (fun n => (ratio (e n)-1)*(J n-leading (reference (e n).τ) (t n))/(t n)^2)
      atTop (𝓝 0) := by
  have hu := w.rate.const_mul C
  rw [mul_zero] at hu
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [w.first] with n hn
  have hp := scale_pos w.scale n
  rw [Function.comp_apply,abs_div,abs_mul,abs_of_nonneg (sq_nonneg (t n)),div_le_iff₀ (pow_pos hp _)]
  linarith only [mul_le_mul_of_nonneg_left hn (abs_nonneg (ratio (e n)-1))]

theorem compare (hρ : 0 ≤ ρ) (hd : Weighted e t s₀ (ratio ∘ e) h g ρ) :
    InnerComparison e t ρ I J := by
  intro η hη
  let L := 2+2*Spectrum.meanSquare
  let K := factor L ρ
  have hk : 0 < K := factor_pos phase_kernel.positive hρ
  have hw := (hd (η/K) (div_pos hη hk)).const_mul hk
  rw [mul_zero] at hw
  have hz := w.moment_limit.const_mul (-second L ρ)
  rw [mul_zero] at hz
  apply (((hw.add_error hz).add_error w.common).add_error w.leading_limit).mono
  filter_upwards [w.start, w.candidate, w.referenceProfile, w.ratio_le] with n hs hp hq hr
  have ht := scale_pos w.scale n
  have hu := integrated hp hq phase_kernel (ht.le.trans hs.1) hr
  change _ ≤ K * _ + second L ρ * _ at hu
  rw [← leading_identity]
  simp only [Function.comp_apply, ← mul_div_assoc, ← add_div]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have he : K*(η/K*t n*excessPos (e n) ρ) = η*t n*excessPos (e n) ρ := by field_simp
  linarith only [hu,he]

end Window
end HawkingRadiation.Density
