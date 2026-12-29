import HawkingRadiation.BinetAbel

/-! Pair the two unsymmetrized, absolutely integrable Abel kernels before
taking the regulator to zero. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped ENNReal

private lemma measure_integral (f : ℝ → ℝ) :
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

private instance : IsFiniteMeasure binetMeasure := by
  constructor
  by_contra! h
  have hm := binetMeasure_mass
  rw [Measure.real, top_unique h, ENNReal.toReal_top] at hm
  norm_num at hm

private lemma fourth_integrable : Integrable (fun a : ℝ => a^4) binetMeasure := by
  have he : (∫ a, a^4 ∂binetMeasure) = 1/504 := by
    rw [measure_integral, ← planck_fifth]
    exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => by ring)
  by_contra hn
  rw [integral_undef hn] at he
  norm_num at he

private def halfKernel (ε : ℝ) (p : ℝ × ℝ) :=
  -(p.1^4*(p.2^2+ε^2-p.1^2)) / ((p.2^2+ε^2-p.1^2)^2+(2*ε*p.1)^2)

private lemma half_bound {ε : ℝ} (hε : 0 < ε) (a v : ℝ) :
    |halfKernel ε (a,v)| ≤ a^4/ε^2 := by
  let u := v^2+ε^2-a^2
  have hd : ε^4 ≤ u^2+(2*ε*a)^2 := by
    unfold u
    rw [← binet_denominator]
    rw [show ε^4 = ε^2 * ε^2 by ring]
    exact mul_le_mul (show ε^2 ≤ (a-v)^2+ε^2 by nlinarith)
        (show ε^2 ≤ (a+v)^2+ε^2 by nlinarith) (sq_nonneg ε) (by positivity)
  have hp := lt_of_lt_of_le (by positivity) hd
  have hh : |u| * ε^2 ≤ u^2+(2*ε*a)^2 := by
    nlinarith [sq_nonneg (|u|-ε^2), sq_abs u, sq_nonneg (2*ε*a)]
  change |-(a^4*u)/(u^2+(2*ε*a)^2)| ≤ _
  rw [abs_div, abs_neg, abs_mul, abs_of_nonneg (by positivity : 0 ≤ a^4), abs_of_pos hp,
    div_le_div_iff₀ hp (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

private lemma half_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (halfKernel ε) (binetMeasure.prod binetMeasure) := by
  refine ((fourth_integrable.div_const (ε^2)).comp_fst binetMeasure).mono'
    (Measurable.aestronglyMeasurable (by unfold halfKernel; fun_prop)) ?_
  filter_upwards with p
  rw [Real.norm_eq_abs]
  exact half_bound hε _ _

private lemma half_integral {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    2 * (∫ v, halfKernel ε (a,v) ∂binetMeasure) = a^4*abelBinet ε a := by
  rw [measure_integral, abelBinet_formula hε, ← mul_assoc, ← integral_const_mul,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro v _
  unfold halfKernel
  dsimp only
  ring

theorem abelBinet_weighted_int {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun a => a^5*occupation a*abelBinet ε a) (Ioi 0) := by
  have hi := (half_integrable hε).integral_prod_left.const_mul (2:ℝ)
  simp_rw [half_integral hε] at hi
  unfold binetMeasure at hi
  rw [integrable_withDensity_iff (by unfold occupation; fun_prop)
    (Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))] at hi
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  have ha' : 0 < a := ha
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity : 0 < 2*π*a))
  rw [ENNReal.toReal_ofReal (by unfold occupation; positivity)]
  ring

theorem abelBinet_product {ε : ℝ} (hε : 0 < ε) :
    (∫ a in Ioi 0, a^5*occupation a*abelBinet ε a) =
      ∫ p, binetKernel p.1 p.2 ε ∂binetMeasure.prod binetMeasure := by
  have hh (p : ℝ × ℝ) : binetKernel p.1 p.2 ε =
      halfKernel ε p + halfKernel ε p.swap := by
    rw [← binet_symmetrize]
    unfold halfKernel
    simp [sub_eq_add_neg, neg_div]
  simp_rw [hh]
  have hi := half_integrable hε
  rw [integral_add hi (show Integrable (fun p => halfKernel ε p.swap)
      (binetMeasure.prod binetMeasure) from hi.swap),
    integral_prod_swap, ← two_mul, integral_prod _ hi, ← integral_const_mul]
  simp_rw [half_integral hε, measure_integral]
  exact setIntegral_congr_fun measurableSet_Ioi (fun _ _ => by ring)

end HawkingRadiation.Finite
