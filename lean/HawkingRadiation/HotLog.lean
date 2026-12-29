import HawkingRadiation.BinetPlanck
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! Logarithmic part of the Planck weight, on the full line and below a cutoff. -/
noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology
namespace HawkingRadiation.Uniform

def logPlanck (k : ℝ) := -log (1-exp (-k))

lemma logPlanck_nonneg {k : ℝ} (hk : 0 < k) : 0 ≤ logPlanck k := by
  have he := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hk))
  exact neg_nonneg.mpr (log_nonpos he.le (sub_le_self _ (exp_pos _).le))

private def logTerm (p j : ℕ) (k : ℝ) :=
  k^p * exp (-(((j:ℝ)+1)*k)) / ((j:ℝ)+1)

private lemma integral_term (p j : ℕ) :
    (∫ k in Ioi 0, logTerm p j k) = (p.factorial:ℝ)*(1/((j:ℝ)+1)^(p+2)) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (p:ℝ)+1) (r := (j:ℝ)+1)
    (by positivity) (by positivity)
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_add_one p, rpow_natCast] at he
  simp_rw [rpow_natCast] at he
  unfold logTerm
  rw [integral_div, he, div_pow, one_pow, show p+2 = p+1+1 by omega, pow_succ _ (p+1)]
  field_simp

private lemma sum_terms (p : ℕ) {k : ℝ} (hk : 0 < k) :
    (∑' j, logTerm p j k) = k^p * logPlanck k := by
  have he : |exp (-k)| < 1 := by
    rw [abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hk)
  unfold logPlanck
  rw [← (hasSum_pow_div_log_of_abs_lt_one he).tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  unfold logTerm
  rw [← exp_nat_mul, Nat.cast_add_one, mul_neg, mul_div_assoc]

/-- Every nonnegative integer moment comes from a single zeta value. -/
theorem logPlanck_moment {p : ℕ} {Z : ℝ}
    (hZ : HasSum (fun j : ℕ => 1/(j:ℝ)^(p+2)) Z) :
    (∫ k in Ioi 0, k^p * logPlanck k) = (p.factorial:ℝ)*Z := by
  have hz : HasSum (fun j : ℕ => 1/((j:ℝ)+1)^(p+2)) Z := by
    simpa using (hasSum_nat_add_iff' 1).2 hZ
  have hint (j : ℕ) : IntegrableOn (logTerm p j) (Ioi 0) := by
    by_contra hn
    have hh := integral_term p j
    rw [integral_undef hn] at hh
    exact (by positivity : 0 < (p.factorial:ℝ)*(1/((j:ℝ)+1)^(p+2))).ne hh
  have hs : Summable (fun j => ∫ k in Ioi 0, ‖logTerm p j k‖) := by
    refine (hz.summable.mul_left (p.factorial:ℝ)).congr (fun j => ?_)
    rw [← integral_term]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k hk
    have h : 0 < k := hk
    exact (norm_of_nonneg (by unfold logTerm; positivity : 0 ≤ logTerm p j k)).symm
  calc
    _ = ∫ k in Ioi 0, ∑' j, logTerm p j k :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hk => (sum_terms p hk).symm)
    _ = ∑' j, ∫ k in Ioi 0, logTerm p j k :=
      (integral_tsum_of_summable_integral_norm hint hs).symm
    _ = _ := by simp_rw [integral_term, tsum_mul_left, hz.tsum_eq]

theorem logPlanck_integrable_moment (p : ℕ) :
    IntegrableOn (fun k => k^p * logPlanck k) (Ioi 0) := by
  have hs := Real.summable_one_div_nat_pow.mpr (by omega : 1 < p+2)
  have hz := hs.tsum_pos (fun _ => by positivity) 1 (by norm_num)
  by_contra hn
  have he := logPlanck_moment hs.hasSum
  rw [integral_undef hn] at he
  exact (mul_pos (by positivity) hz).ne he

theorem integral_logPlanck : (∫ k in Ioi 0, logPlanck k) = π^2/6 := by
  simpa using logPlanck_moment (p := 0) hasSum_zeta_two

theorem logPlanck_integrable : IntegrableOn logPlanck (Ioi 0) := by
  simpa using logPlanck_integrable_moment 0


lemma exp_minus_five {y : ℝ} (hy : 5 ≤ y) : exp (-y) ≤ 1/148 := by
  rw [exp_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  refine le_trans ?_ (exp_le_exp.mpr hy)
  rw [show (5:ℝ) = ↑(5:ℕ) by norm_num, ← exp_one_pow]
  exact le_trans (by norm_num : (148:ℝ) ≤ 2.7182818283^5)
    (pow_le_pow_left₀ (by norm_num) exp_one_gt_d9.le _)

lemma logPlanck_tail {k : ℝ} (hk : 5 ≤ k) :
    logPlanck k ≤ 2*exp (-k) := by
  have he := exp_minus_five hk
  have hp := exp_pos (-k)
  have hc : 0 < 1-exp (-k) := by linarith
  unfold logPlanck
  rw [← log_inv]
  refine (log_le_sub_one_of_pos (inv_pos.mpr hc)).trans ?_
  rw [sub_le_iff_le_add, ← one_div, div_le_iff₀ hc]
  nlinarith

/-- The logarithmic gain at either cutoff. A tail from five already suffices. -/
theorem logPlanck_lower {y : ℝ} (hy : 5 ≤ y) :
    1.63 < ∫ k in Ioc 0 y, logPlanck k := by
  have h0 : 0 ≤ y := by linarith
  have hi : IntegrableOn (fun k => exp (-k)) (Ioi y) := by
    by_contra hn
    have hh := integral_exp_neg_Ioi y
    rw [integral_undef hn] at hh
    exact (exp_pos _).ne hh
  have ht := setIntegral_mono_on (logPlanck_integrable.mono_set (Ioi_subset_Ioi h0))
    (hi.const_mul 2) measurableSet_Ioi (fun _ hk => logPlanck_tail (hy.trans (le_of_lt hk)))
  rw [integral_const_mul, integral_exp_neg_Ioi] at ht
  rw [← intervalIntegral.integral_of_le h0,
    ← intervalIntegral.integral_Ioi_sub_Ioi logPlanck_integrable h0, integral_logPlanck]
  nlinarith [exp_minus_five hy, pi_gt_d4]

end HawkingRadiation.Uniform
