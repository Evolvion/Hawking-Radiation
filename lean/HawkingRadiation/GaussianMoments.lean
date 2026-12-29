import HawkingRadiation.HotLog
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! Exact Gaussian moments on the positive half line. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

def gauss (s k : ℝ) := exp (-(k/s)^2)
def W (s : ℝ) := s*√π/2

lemma W_pos {s : ℝ} (hs : 0 < s) : 0 < W s := by unfold W; positivity

private lemma scale {s : ℝ} (hs : 0 < s) (f : ℝ → ℝ) :
    (∫ k in Ioi 0, gauss s k*f (k/s)) = s*∫ x in Ioi 0, exp (-x^2)*f x := by
  have he := integral_comp_mul_left_Ioi' (fun k => gauss s k*f (k/s)) 0 hs
  rw [mul_zero, smul_eq_mul] at he
  simpa only [gauss, mul_div_cancel_left₀ _ hs.ne'] using he.symm

theorem gauss_mass {s : ℝ} (hs : 0 < s) :
    (∫ k in Ioi 0, gauss s k) = W s := by
  have he := scale hs (fun _ => 1)
  simp only [mul_one] at he
  have hi := integral_gaussian_Ioi 1
  simp only [neg_mul, one_mul, div_one] at hi
  rw [he, hi]
  unfold W
  ring

theorem gauss_linear {s : ℝ} (hs : 0 < s) :
    (∫ k in Ioi 0, gauss s k*k) = s^2/2 := by
  have he := scale hs (fun x => s*x)
  have hi := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 1) (by norm_num) (by norm_num)
  rw [show ((1:ℝ)+1)/2=1 by norm_num, Gamma_one] at hi
  simp only [rpow_one, rpow_two, mul_one] at hi
  simp_rw [mul_div_cancel₀ _ hs.ne'] at he
  rw [he]
  simp_rw [show ∀ x : ℝ, exp (-x^2)*(s*x) = s*(x*exp (-x^2)) by intro x; ring]
  rw [integral_const_mul, hi]
  ring

theorem gauss_square {s : ℝ} (hs : 0 < s) :
    (∫ k in Ioi 0, gauss s k*(k/s)^2) = W s/2 := by
  have he := scale hs (fun x => x^2)
  have hi := integral_rpow_mul_exp_neg_rpow (p := 2) (q := 2) (by norm_num) (by norm_num)
  rw [show ((2:ℝ)+1)/2=1/2+1 by norm_num, Gamma_add_one (by norm_num),
    Gamma_one_half_eq] at hi
  simp only [rpow_two] at hi
  rw [he]
  simp_rw [show ∀ x : ℝ, exp (-x^2)*x^2 = x^2*exp (-x^2) by intro x; ring]
  rw [hi]
  unfold W
  ring

private lemma exp_log_square :
    (∫ x in Ioi 0, exp (-x^2)*log x) = -√π*(eulerMascheroniConstant+2*log 2)/4 := by
  have he := (hasDerivAt_Gamma_of_pos one_half_pos).unique hasDerivAt_Gamma_one_half
  conv_rhs => rw [← he, ← integral_comp_rpow_Ioi_of_pos zero_lt_two, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
  have hx' : 0 < x := hx
  have hr : (x ^ (2:ℝ)) ^ (1 / (2:ℝ) - 1) = x⁻¹ := by
    rw [← rpow_mul hx'.le]
    norm_num
    rw [rpow_neg hx'.le, rpow_one]
  rw [smul_eq_mul, hr, Real.log_rpow hx', rpow_two]
  norm_num
  field_simp
  ring

theorem gauss_log {s : ℝ} (hs : 0 < s) :
    (∫ k in Ioi 0, gauss s k*log (k/s)) = W s*(-eulerMascheroniConstant/2-log 2) := by
  rw [scale hs log, exp_log_square]
  unfold W
  ring

theorem gauss_integrable {s : ℝ} (hs : 0 < s) : IntegrableOn (gauss s) (Ioi 0) := by
  by_contra hn
  have he := gauss_mass hs
  rw [integral_undef hn] at he
  exact (W_pos hs).ne he

theorem gauss_linear_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun k => gauss s k*k) (Ioi 0) := by
  by_contra hn
  have he := gauss_linear hs
  rw [integral_undef hn] at he
  exact (by positivity : 0 < s^2/2).ne he

theorem gauss_square_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun k => gauss s k*(k/s)^2) (Ioi 0) := by
  by_contra hn
  have he := gauss_square hs
  rw [integral_undef hn] at he
  exact (half_pos (W_pos hs)).ne he

theorem gauss_log_integrable {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun k => gauss s k*log (k/s)) (Ioi 0) := by
  by_contra hn
  have he := gauss_log hs
  rw [integral_undef hn] at he
  exact (mul_neg_of_pos_of_neg (W_pos hs)
    (by linarith [one_half_lt_eulerMascheroniConstant, log_pos (by norm_num : (1:ℝ) < 2)] :
      -eulerMascheroniConstant/2-log 2 < 0)).ne' he


lemma exp_cubic {x : ℝ} (hx : 0 ≤ x) :
    1-x+x^2/2-x^3/6 ≤ exp (-x) := by
  let f (z : ℝ) := (1-z+z^2/2-z^3/6)*exp z
  have hd (z : ℝ) : HasDerivAt f (-(z^3/6)*exp z) z := by
    have hz := hasDerivAt_id' z
    have ht := (((hz.const_sub 1).add ((hz.pow 2).div_const 2)).sub
      ((hz.pow 3).div_const 6)).mul (hasDerivAt_exp z)
    convert ht using 1
    dsimp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hm : AntitoneOn f (Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact (fun z _ => (hd z).continuousAt.continuousWithinAt)
    · exact fun z _ => (hd z).differentiableAt.differentiableWithinAt
    · intro z hz
      have hh : 0 ≤ z := interior_subset hz
      rw [(hd z).deriv]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (exp_pos _).le
  have hu := hm self_mem_Ici hx hx
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  simpa [f] using hu

private lemma zeta_eight : HasSum (fun n : ℕ => 1/(n:ℝ)^8) (π^8/9450) := by
  have b₅ : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have b₆ : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b₅]
  have b₇ : bernoulli' 7 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b₅, b₆]
  have b₈ : bernoulli 8 = -1/30 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b₅, b₆, b₇]
  convert hasSum_zeta_nat (show 4 ≠ 0 by decide) using 1
  norm_num [b₈, Nat.factorial]
  ring

def cubicMoment (s : ℝ) :=
  π^2/6 - 2*(π^4/90)/s^2 + 12*(π^6/945)/s^4 - 120*(π^8/9450)/s^6

private def lowerLog (s k : ℝ) :=
  logPlanck k - k^2*logPlanck k/s^2 + k^4*logPlanck k/(2*s^4) -
    k^6*logPlanck k/(6*s^6)

lemma logPlanck_gaussian_integrable (s : ℝ) :
    IntegrableOn (fun k => gauss s k*logPlanck k) (Ioi 0) := by
  apply logPlanck_integrable.mono'
    (Measurable.aestronglyMeasurable (by unfold logPlanck gauss; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hn := logPlanck_nonneg hk
  have hp : 0 ≤ gauss s k := (exp_pos _).le
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hn)]
  exact mul_le_of_le_one_left hn (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

theorem cubicMoment_le {s : ℝ} (hs : 0 < s) :
    cubicMoment s ≤ ∫ k in Ioi 0, gauss s k*logPlanck k := by
  have hi := logPlanck_integrable
  have h₂ := (logPlanck_integrable_moment 2).div_const (s^2)
  have h₄ := (logPlanck_integrable_moment 4).div_const (2*s^4)
  have h₆ := (logPlanck_integrable_moment 6).div_const (6*s^6)
  have ht : IntegrableOn (lowerLog s) (Ioi 0) := ((hi.sub h₂).add h₄).sub h₆
  have he : (∫ k in Ioi 0, lowerLog s k) = cubicMoment s := by
    unfold lowerLog cubicMoment
    erw [integral_sub ((hi.sub h₂).add h₄) h₆, integral_add (hi.sub h₂) h₄,
         integral_sub hi h₂, integral_logPlanck, integral_div, integral_div, integral_div,
         logPlanck_moment (p := 2) hasSum_zeta_four,
         logPlanck_moment (p := 4) Finite.hasSum_zeta_six,
         logPlanck_moment (p := 6) zeta_eight]
    norm_num [Nat.factorial]
    ring
  rw [← he]
  apply setIntegral_mono_on ht (logPlanck_gaussian_integrable s) measurableSet_Ioi
  intro k hk
  have hh := mul_le_mul_of_nonneg_right (exp_cubic (sq_nonneg (k/s))) (logPlanck_nonneg hk)
  unfold lowerLog gauss
  refine le_trans (le_of_eq ?_) hh
  field_simp

end HawkingRadiation.Uniform
