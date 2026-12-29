import HawkingRadiation.Binet
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.ZetaValues
import Mathlib.MeasureTheory.Measure.WithDensity

noncomputable section

open MeasureTheory Set Real Filter
open scoped Topology ENNReal

namespace HawkingRadiation.Finite

/-- Thermal occupation in the dimensionless variable a. -/
def occupation (a : ℝ) := 1/(exp (2*π*a)-1)

def planckMode (p n : ℕ) (a : ℝ) :=
  a^p * exp (-(((n:ℝ)+1)*(2*π)*a))

lemma integral_planckMode (p n : ℕ) :
    (∫ a in Ioi 0, planckMode p n a) = (p.factorial:ℝ)/(2*π)^(p+1) *
      (1/((n:ℝ)+1)^(p+1)) := by
  have he := integral_rpow_mul_exp_neg_mul_Ioi (a := (p:ℝ)+1) (r := ((n:ℝ)+1)*(2*π))
    (by positivity) (by positivity)
  rw [add_sub_cancel_right, Gamma_nat_eq_factorial, ← Nat.cast_add_one p, rpow_natCast] at he
  simp_rw [rpow_natCast] at he
  unfold planckMode
  rw [he, div_pow, mul_pow, one_pow, ← div_div]
  ring

lemma planckMode_sum (p : ℕ) {a : ℝ} (ha : 0 < a) :
    (∑' n, planckMode p n a) = a^p * occupation a := by
  have hp : 0 < 2*π*a := by positivity
  have hs := hasSum_geometric_of_lt_one (exp_pos (-(2*π*a))).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))
  have he (n : ℕ) : planckMode p n a = a^p * exp (-(2*π*a)) * exp (-(2*π*a))^n := by
    unfold planckMode
    rw [← exp_nat_mul, mul_assoc (a^p), ← exp_add]
    ring_nf
  simp_rw [he, tsum_mul_left, hs.tsum_eq]
  unfold occupation
  rw [exp_neg]
  have h : exp (2*π*a) - 1 ≠ 0 :=
    (sub_pos.mpr (one_lt_exp_iff.mpr hp)).ne'
  field_simp

/-- Polynomially weighted exponential series. -/
def thermalSeries (p j : ℕ) (a : ℝ) :=
  ∑' n : ℕ, ((n:ℝ)+1)^j * planckMode p n a

theorem thermalSeries_zero (p : ℕ) {a : ℝ} (ha : 0 < a) :
    thermalSeries p 0 a = a^p * occupation a := by
  simpa only [thermalSeries, pow_zero, one_mul] using planckMode_sum p ha

/-- Shifted exponential moments with a polynomial weight in the mode index. -/
theorem thermalSeries_integral {p j k : ℕ} (hj : p+1 = k+j) (hk : k ≠ 0)
    {Z : ℝ} (hZ : HasSum (fun n : ℕ => 1/(n:ℝ)^k) Z) :
    (∫ a in Ioi 0, thermalSeries p j a) = (p.factorial:ℝ)/(2*π)^(p+1)*Z := by
  have hZ' : HasSum (fun n : ℕ => 1/((n:ℝ)+1)^k) Z := by
    simpa [hk] using (hasSum_nat_add_iff' 1).2 hZ
  let F (n : ℕ) (a : ℝ) := ((n:ℝ)+1)^j * planckMode p n a
  have he (n : ℕ) : (∫ a in Ioi 0, F n a) = (p.factorial:ℝ)/(2*π)^(p+1) *
      (1/((n:ℝ)+1)^k) := by
    unfold F
    rw [integral_const_mul, integral_planckMode, hj, pow_add, pow_add]
    field_simp
  have hint (n : ℕ) : IntegrableOn (F n) (Ioi 0) := by
    by_contra hn
    have hh := he n
    rw [integral_undef hn] at hh
    exact (by positivity : 0 < (p.factorial:ℝ)/(2*π)^(p+1)*(1/((n:ℝ)+1)^k)).ne hh
  have hsum : Summable (fun n => ∫ a in Ioi 0, ‖F n a‖) := by
    apply (hZ'.summable.mul_left ((p.factorial:ℝ)/(2*π)^(p+1))).congr
    intro n
    rw [← he]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    dsimp only
    rw [Real.norm_eq_abs, abs_of_nonneg]
    unfold F planckMode
    have : 0 < a := ha
    positivity
  change (∫ a in Ioi 0, ∑' n, F n a) = _
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  simp_rw [he, tsum_mul_left, hZ'.tsum_eq]

/-- A positive integer moment from its corresponding zeta sum. -/
theorem planck_moment {p : ℕ} {Z : ℝ} (hZ : HasSum
    (fun n : ℕ => 1/(n:ℝ)^(p+1)) Z) :
    (∫ a in Ioi 0, a^p * occupation a) =
      (p.factorial:ℝ)/(2*π)^(p+1)*Z := by
  rw [← thermalSeries_integral (j := 0) rfl (by omega) hZ]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ ha => (thermalSeries_zero p ha).symm)

lemma hasSum_zeta_six : HasSum (fun n : ℕ => 1/(n:ℝ)^6) (π^6 / 945) := by
  have b₅ : bernoulli' 5 = 0 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose]
  have b₆ : bernoulli 6 = 1/42 := by
    rw [bernoulli_eq_bernoulli'_of_ne_one (by decide), bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b₅]
  convert hasSum_zeta_nat (show 3 ≠ 0 by decide) using 1
  norm_num [b₆, Nat.factorial]
  ring

theorem planck_first : (∫ a in Ioi 0, a*occupation a) = 1/24 := by
  have h := planck_moment (p := 1) hasSum_zeta_two
  norm_num at h
  rw [h]
  field_simp
  ring

theorem planck_third : (∫ a in Ioi 0, a^3*occupation a) = 1/240 := by
  rw [planck_moment (p := 3) hasSum_zeta_four]
  norm_num [Nat.factorial]
  field_simp
  ring

theorem planck_fifth : (∫ a in Ioi 0, a^5*occupation a) = 1/504 := by
  rw [planck_moment (p := 5) hasSum_zeta_six]
  norm_num [Nat.factorial]
  field_simp
  ring


/-- The measure whose square occurs in the Binet integral. -/
def binetMeasure : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity (fun a => ENNReal.ofReal (a * occupation a))

private lemma binetMeasure_integral (f : ℝ → ℝ) :
    (∫ a, f a ∂binetMeasure) = ∫ a in Ioi 0, (a * occupation a) * f a := by
  unfold binetMeasure
  rw [integral_withDensity_eq_integral_toReal_smul
    (by unfold occupation; fun_prop) (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  have ha' : 0 < a := ha
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*π*a))
  dsimp only
  rw [ENNReal.toReal_ofReal (by unfold occupation; positivity), smul_eq_mul]

theorem binetMeasure_mass : binetMeasure.real univ = 1/24 := by
  simpa [integral_const, planck_first] using binetMeasure_integral (fun _ => 1)

theorem binetMeasure_moment : (∫ a, a^2 ∂binetMeasure) = 1/240 := by
  rw [binetMeasure_integral, ← planck_third]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => by ring)

theorem planck_second_normalized :
    (∫ a in Ioi 0, a^5*occupation a) / (∫ a in Ioi 0, a^3*occupation a) = 10/21 := by
  rw [planck_fifth, planck_third]
  norm_num

/-- No numerical inputs. The Binet integral after symmetrization and
normalization gives the additive correction in the digamma average. -/
theorem planck_binet_correction :
    Tendsto (fun ε => (∫ p, binetKernel p.1 p.2 ε ∂binetMeasure.prod binetMeasure)
        / (∫ a in Ioi 0, a^3*occupation a)) (𝓝 0) (𝓝 (1/12 : ℝ)) := by
  have : IsFiniteMeasure binetMeasure := by
    constructor
    by_contra! h
    have hm := binetMeasure_mass
    rw [Measure.real, top_unique h, ENNReal.toReal_top] at hm
    norm_num at hm
  have : NullSingletonClass binetMeasure := by unfold binetMeasure; infer_instance
  have hn : (∫ a, a^2 ∂binetMeasure) ≠ 0 := by rw [binetMeasure_moment]; norm_num
  have hint : Integrable (fun x : ℝ => x^2) binetMeasure := by
    by_contra hh
    exact hn (integral_undef hh)
  rw [planck_third, ← binetMeasure_moment]
  exact tendsto_binet_correction binetMeasure hint binetMeasure_mass hn


/-- The absolutely convergent real zeta(5) series. -/
def zetaFive := ∑' n : ℕ, 1/(n:ℝ)^5

theorem planck_fourth :
    (∫ a in Ioi 0, a^4*occupation a) = 3*zetaFive/(4*π^5) := by
  have hc : HasSum (fun n : ℕ => 1/(n:ℝ)^5) zetaFive :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)).hasSum
  rw [planck_moment (p := 4) hc]
  norm_num [Nat.factorial]
  ring

theorem planck_first_normalized :
    (∫ a in Ioi 0, a^4*occupation a) / (∫ a in Ioi 0, a^3*occupation a) =
      180*zetaFive/π^5 := by
  rw [planck_fourth, planck_third]
  ring


private lemma thermalSeries_expand (p j : ℕ) (a : ℝ) :
    thermalSeries p j a = a^p * ∑' n : ℕ,
      ((n:ℝ)+1)^j * exp (-(2*π*a))^(n+1) := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold planckMode
  rw [← exp_nat_mul]
  push_cast
  ring_nf

theorem thermalSeries_one (p : ℕ) {a : ℝ} (ha : 0 < a) :
    thermalSeries p 1 a = a^p*occupation a*(1+occupation a) := by
  have hp : 0 < 2*π*a := by positivity
  have hr : ‖exp (-(2*π*a))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
  generalize ht : exp (-(2*π*a)) = t at hr
  have he := (hasSum_nat_add_iff' 1).2 (hasSum_coe_mul_geometric_of_norm_lt_one (r := t) hr)
  simp only [Nat.cast_add, Nat.cast_one, Finset.sum_range_one, Nat.cast_zero,
    zero_mul, sub_zero] at he
  rw [thermalSeries_expand]
  simp only [pow_one]
  rw [ht, he.tsum_eq, ← ht, exp_neg]
  unfold occupation
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr hp)
  field_simp
  ring

theorem thermalSeries_two (p : ℕ) {a : ℝ} (ha : 0 < a) :
    thermalSeries p 2 a = a^p*occupation a*(1+occupation a)*(1+2*occupation a) := by
  have hp : 0 < 2*π*a := by positivity
  have hr : ‖exp (-(2*π*a))‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
    exact exp_lt_one_iff.mpr (neg_lt_zero.mpr hp)
  generalize ht : exp (-(2*π*a)) = t at hr
  have he := (hasSum_nat_add_iff' 1).2 (hasSum_sq_mul_geometric_of_norm_lt_one (r := t) hr)
  simp only [Nat.cast_add, Nat.cast_one, Finset.sum_range_one, Nat.cast_zero,
    zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at he
  rw [thermalSeries_expand, ht, he.tsum_eq, ← ht]
  unfold occupation
  rw [exp_neg]
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr hp)
  field_simp
  ring

end HawkingRadiation.Finite
