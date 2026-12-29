import HawkingRadiation.BinetPlanck
import HawkingRadiation.Coefficients

/-! Exact Planck averages of S(a), a S(a), and the quadratic hyperbolic term.
The proof uses positive exponential series instead of boundary terms. -/
noncomputable section
namespace HawkingRadiation.Finite

open MeasureTheory Set Real

def sineFactor (a : ℝ) := (π*(cosh (π*a)/sinh (π*a)) - 1/a)/2

def meanA : ℝ := 180*zetaFive/π^5

def average (f : ℝ → ℝ) :=
  (∫ a in Ioi 0, a^3 * occupation a * f a) / (∫ a in Ioi 0, a^3 * occupation a)

private lemma exp_double {a : ℝ} :
    exp (2*π*a) = exp (π*a)^2 := by rw [← exp_nat_mul]; push_cast; ring_nf

private lemma occupation_coth {a : ℝ} (ha : 0 < a) :
    cosh (π*a)/sinh (π*a) = 1 + 2*occupation a := by
  have he : 0 < exp (π*a)^2 - 1 := by
    rw [← exp_double, sub_pos, one_lt_exp_iff]
    positivity
  unfold occupation
  rw [cosh_eq, sinh_eq, exp_neg, exp_double]
  field_simp
  ring

private lemma occupation_sinh {a : ℝ} (ha : 0 < a) :
    1/(sinh (π*a))^2 = 4*occupation a*(1+occupation a) := by
  have he : 0 < exp (π*a)^2 - 1 := by
    rw [← exp_double, sub_pos, one_lt_exp_iff]
    positivity
  unfold occupation
  rw [sinh_eq, exp_neg, exp_double]
  field_simp
  ring

private lemma zetaFive_pos : 0 < zetaFive := by
  have hs := Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)
  exact hs.tsum_pos (fun _ => by positivity) 1 (by norm_num)

private lemma integral_series_4_1 :
    (∫ a in Ioi 0, thermalSeries 4 1 a) = 1/(120*π) := by
  rw [thermalSeries_integral (by decide) (by decide) hasSum_zeta_four]
  norm_num [Nat.factorial]
  field_simp
  ring

private lemma integral_series_5_1 :
    (∫ a in Ioi 0, thermalSeries 5 1 a) = 15*zetaFive/(8*π^6) := by
  have hs : HasSum (fun n : ℕ => 1/(n:ℝ)^5) zetaFive :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 5)).hasSum
  rw [thermalSeries_integral (by decide) (by decide) hs]
  norm_num [Nat.factorial]
  ring

private lemma integral_series_5_2 :
    (∫ a in Ioi 0, thermalSeries 5 2 a) = 1/(48*π^2) := by
  rw [thermalSeries_integral (by decide) (by decide) hasSum_zeta_four]
  norm_num [Nat.factorial]
  field_simp
  ring

private lemma int_pos {f : ℝ → ℝ} (hf : 0 < ∫ a in Ioi 0, f a) :
    IntegrableOn f (Ioi 0) := by
  by_contra hn
  exact hf.ne' (integral_undef hn)

private lemma integral_sine (p : ℕ)
    (hu : 0 < ∫ a in Ioi 0, thermalSeries (p+1) 1 a)
    (hv : 0 < ∫ a in Ioi 0, a^(p+1)*occupation a)
    (hw : 0 < ∫ a in Ioi 0, a^p*occupation a) :
    (∫ a in Ioi 0, a^(p+1)*occupation a*sineFactor a) =
      π*(∫ a in Ioi 0, thermalSeries (p+1) 1 a)
      - (π/2)*(∫ a in Ioi 0, a^(p+1)*occupation a)
      - (1/2)*(∫ a in Ioi 0, a^p*occupation a) := by
  have hy := (int_pos hu).const_mul π
  have hz := (int_pos hv).const_mul (π/2)
  have ht := (int_pos hw).const_mul (1/2)
  erw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
      ← integral_sub hy hz, ← integral_sub (hy.sub hz) ht]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only [Pi.sub_apply]
  have ha' : 0 < a := ha
  unfold sineFactor
  rw [occupation_coth ha', thermalSeries_one _ ha', pow_succ]
  field_simp
  ring

theorem average_first : average (fun a => a) = meanA := by
  unfold average meanA
  rw [← planck_first_normalized]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  ring

theorem average_second : average (fun a => a^2) = h := by
  unfold average h
  rw [← planck_second_normalized]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro a _
  ring


theorem average_sine_first : average (fun a => a*sineFactor a) = (3-π*meanA)/2 := by
  have hp := zetaFive_pos
  have hu : 0 < ∫ a in Ioi 0, thermalSeries 4 1 a := by rw [integral_series_4_1]; positivity
  have hv : 0 < ∫ a in Ioi 0, a^4*occupation a := by rw [planck_fourth]; positivity
  have hw : 0 < ∫ a in Ioi 0, a^3*occupation a := by rw [planck_third]; positivity
  have he := integral_sine 3 hu hv hw
  norm_num only [Nat.reduceAdd] at he
  unfold average meanA
  simp_rw [show ∀ a : ℝ, a^3*occupation a*(a*sineFactor a) =
      a^4*occupation a*sineFactor a by intro a; ring]
  rw [he, integral_series_4_1, planck_fourth, planck_third]
  field_simp
  ring

theorem average_sine_second :
    average (fun a => a^2*sineFactor a) = 2*meanA-π*h/2 := by
  have hp := zetaFive_pos
  have hu : 0 < ∫ a in Ioi 0, thermalSeries 5 1 a := by rw [integral_series_5_1]; positivity
  have hv : 0 < ∫ a in Ioi 0, a^5*occupation a := by rw [planck_fifth]; positivity
  have hw : 0 < ∫ a in Ioi 0, a^4*occupation a := by rw [planck_fourth]; positivity
  have he := integral_sine 4 hu hv hw
  norm_num only [Nat.reduceAdd] at he
  unfold average meanA h
  simp_rw [show ∀ a : ℝ, a^3*occupation a*(a^2*sineFactor a) =
      a^5*occupation a*sineFactor a by intro a; ring]
  rw [he, integral_series_5_1, planck_fourth, planck_fifth, planck_third]
  field_simp
  ring

theorem average_hyperbolic :
    average (fun a => a^2/(sinh (π*a))^2) = 5/π*(2/π-meanA) := by
  have hp := zetaFive_pos
  have hu : 0 < ∫ a in Ioi 0, thermalSeries 5 2 a := by rw [integral_series_5_2]; positivity
  have hv : 0 < ∫ a in Ioi 0, thermalSeries 5 1 a := by rw [integral_series_5_1]; positivity
  have he : (∫ a in Ioi 0, a^3*occupation a*(a^2/(sinh (π*a))^2)) =
      2*((∫ a in Ioi 0, thermalSeries 5 2 a) - (∫ a in Ioi 0, thermalSeries 5 1 a)) := by
    rw [← integral_sub (int_pos hu) (int_pos hv), ← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro a ha
    dsimp only
    have ha' : 0 < a := ha
    rw [thermalSeries_two _ ha', thermalSeries_one _ ha',
      show a^2/(sinh (π*a))^2 = a^2*(1/(sinh (π*a))^2) by ring, occupation_sinh ha']
    ring
  unfold average meanA
  rw [he, integral_series_5_2, integral_series_5_1, planck_third]
  field_simp
  ring

end HawkingRadiation.Finite
