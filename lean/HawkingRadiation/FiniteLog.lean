import HawkingRadiation.BinetPlanck
import HawkingRadiation.Coefficients
import Mathlib.NumberTheory.Harmonic.GammaDeriv

/-! The logarithmic Planck moment in terms of the derivative series for zeta(6). -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped Topology


/-- The absolutely convergent derivative series, indexed from one. -/
def zetaSixPrime := -∑' j : ℕ, log ((j:ℝ)+1) / ((j:ℝ)+1)^6

def dZero := h * (137/60 - log (2*π) + zetaSixPrime/(π^6/945))

private lemma summableLog : Summable (fun j : ℕ => log ((j:ℝ)+1)/((j:ℝ)+1)^6) := by
  have hs : Summable (fun j : ℕ => 1/((j:ℝ)+1)^5) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.mpr
      (by decide : 1 < 5))
  refine Summable.of_nonneg_of_le (fun j => div_nonneg
    (log_nonneg (by simp)) (by positivity)) (fun j => ?_) hs
  have h := log_le_self (by positivity : 0 ≤ (j:ℝ)+1)
  field_simp
  linarith

private lemma mode_integrable (p n : ℕ) : IntegrableOn (planckMode p n) (Ioi 0) := by
  by_contra hn
  have he := integral_planckMode p n
  rw [integral_undef hn] at he
  exact (by positivity : 0 < (p.factorial:ℝ)/(2*π)^(p+1)*(1/((n:ℝ)+1)^(p+1))).ne he

private lemma summable_modes {p : ℕ} (hp : 0 < p) :
    Summable (fun n => ∫ t in Ioi 0, planckMode p n t) := by
  simp_rw [integral_planckMode]
  have hs := Real.summable_one_div_nat_pow.mpr (by omega : 1 < p+1)
  exact (show Summable (fun j : ℕ => 1/((j:ℝ)+1)^(p+1)) from
    by simpa using (summable_nat_add_iff 1).2 hs).mul_left _

private def L (n : ℕ) (a : ℝ) := planckMode 5 n a * log a

private lemma abs_log_bound {a : ℝ} (hx : 0 < a) : |log a| ≤ 1/a+a := by
  have hu := log_le_self (inv_pos.mpr hx).le
  rw [log_inv] at hu
  rw [one_div, abs_le]
  constructor <;> linarith [log_le_self hx.le, inv_pos.mpr hx]

private lemma majorant (n : ℕ) :
    ∀ᵐ a ∂volume.restrict (Ioi 0), ‖L n a‖ ≤ planckMode 4 n a + planckMode 6 n a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have hx : 0 < a := ha
  have hlog := abs_log_bound hx
  unfold L
  have hp : 0 < planckMode 5 n a := by unfold planckMode; positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hlog hp.le).trans_eq ?_
  unfold planckMode
  field_simp

private lemma L_integrable (n : ℕ) : IntegrableOn (L n) (Ioi 0) :=
  ((mode_integrable 4 n).add (mode_integrable 6 n)).mono'
    (Measurable.aestronglyMeasurable (by unfold L planckMode; fun_prop)) (majorant n)

private lemma L_summable : Summable (fun n => ∫ t in Ioi 0, ‖L n t‖) := by
  refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
    (fun n => ?_) ((summable_modes (by decide : 0 < 4)).add (summable_modes (by decide : 0 < 6)))
  rw [← integral_add (mode_integrable 4 n) (mode_integrable 6 n)]
  exact integral_mono_ae (L_integrable n).norm
    ((mode_integrable 4 n).add (mode_integrable 6 n)) (majorant n)

private lemma unit_integral :
    (∫ t in Ioi 0, t^5*(log t*exp (-t))) = 120*(137/60-eulerMascheroniConstant) := by
  have ht := (hasDerivAt_Gamma_of_pos (by positivity : 0 < (↑(5:ℕ):ℝ)+1)).deriv
  rw [deriv_Gamma_nat, add_sub_cancel_right] at ht
  simp_rw [rpow_natCast] at ht
  rw [← ht]
  norm_num [harmonic_succ, Nat.factorial]
  ring


private lemma L_value (n : ℕ) :
    (∫ a in Ioi 0, L n a) = 120/(2*π)^6 *
      ((137/60-eulerMascheroniConstant - log (2*π)) * (1/((n:ℝ)+1)^6)
       - log ((n:ℝ)+1)/((n:ℝ)+1)^6) := by
  let c := ((n:ℝ)+1)*(2*π)
  have hc : 0 < c := by unfold c; positivity
  have he : c^5*((∫ a in Ioi 0, L n a) + log c*(∫ a in Ioi 0, planckMode 5 n a)) =
      c⁻¹*(120*(137/60-eulerMascheroniConstant)) := by
    have hu := integral_comp_mul_left_Ioi (fun t => t^5*(log t*exp (-t))) 0 hc
    rw [mul_zero, smul_eq_mul, unit_integral] at hu
    rw [← hu, ← integral_const_mul, ← integral_add (L_integrable n)
      ((mode_integrable 5 n).const_mul (log c)), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    dsimp only
    rw [log_mul hc.ne' (show 0 < a from ha).ne']
    unfold L planckMode c
    ring
  have hg := integral_planckMode 5 n
  norm_num [Nat.factorial] at hg
  rw [hg] at he
  rw [show log c = log ((n:ℝ)+1) + log (2*π) from
    log_mul (by positivity) (by positivity)] at he
  unfold c at he
  field_simp at he ⊢
  linear_combination he

theorem planck_log :
    (∫ a in Ioi 0, a^5*occupation a*log a) =
      120/(2*π)^6*((137/60-eulerMascheroniConstant-log (2*π))*(π^6/945)
      + zetaSixPrime) := by
  have he : (∫ a in Ioi 0, a^5*occupation a*log a) = ∑' n, ∫ t in Ioi 0, L n t := by
    rw [integral_tsum_of_summable_integral_norm L_integrable L_summable]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    unfold L
    dsimp only
    rw [tsum_mul_right, planckMode_sum _ ha]
  have hz : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^6) (π^6/945) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_six
  rw [he]
  simp_rw [L_value, tsum_mul_left]
  rw [Summable.tsum_sub (hz.summable.mul_left _) summableLog, tsum_mul_left, hz.tsum_eq]
  rfl


private lemma positive_moment {p : ℕ} (hp : 0 < p) :
    IntegrableOn (fun a => a^p*occupation a) (Ioi 0) := by
  have hs := Real.summable_one_div_nat_pow.mpr (by omega : 1 < p+1)
  have hz := hs.tsum_pos (fun _ => by positivity) 1 (by norm_num)
  by_contra hn
  have h := planck_moment hs.hasSum
  rw [integral_undef hn] at h
  exact (mul_pos (by positivity) hz).ne h

theorem planck_log_integrable :
    IntegrableOn (fun a => a^5*occupation a*log a) (Ioi 0) := by
  apply ((positive_moment (by decide : 0 < 4)).add
    (positive_moment (by decide : 0 < 6))).mono'
    (Measurable.aestronglyMeasurable (by unfold occupation; fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have hx : 0 < a := ha
  have hlog := abs_log_bound hx
  have hp : 0 < a^5*occupation a := by
    have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*π*a))
    unfold occupation
    positivity
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
  refine (mul_le_mul_of_nonneg_left hlog hp.le).trans_eq ?_
  dsimp only [Pi.add_apply]
  field_simp

theorem logMoment :
    (∫ a in Ioi 0, a^5*occupation a*(log a + eulerMascheroniConstant)) /
      (∫ a in Ioi 0, a^3*occupation a) = dZero := by
  simp_rw [mul_add ( _ * occupation _) (log _)]
  rw [integral_add planck_log_integrable
    ((positive_moment (by decide : 0 < 5)).mul_const eulerMascheroniConstant),
    integral_mul_const, planck_log, planck_fifth, planck_third]
  unfold dZero h
  field_simp
  ring

end HawkingRadiation.Finite
