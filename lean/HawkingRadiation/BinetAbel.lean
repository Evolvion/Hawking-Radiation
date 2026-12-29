import HawkingRadiation.FiniteLinear

/-! A real Abel transform of the Binet kernel. The regulator remains positive
through both Fubini interchanges. -/
noncomputable section
namespace HawkingRadiation.Finite
open MeasureTheory Set Real Filter
open scoped Topology ENNReal

def binetRemainder (t : ℝ) := 1/2 + 1/(exp t - 1) - 1/t

def abelBinet (ε a : ℝ) :=
  -(∫ t in Ioi 0, exp (-ε*t) * cos (a*t) * binetRemainder t)

lemma binetRemainder_sine {t : ℝ} (ht : 0 < t) :
    2 * (∫ v in Ioi 0, sin (v*t) * occupation v) = binetRemainder t := by
  let a := t/(2*π)
  have ha : 0 < a := by unfold a; positivity
  have he := integral_comp_mul_left_Ioi' (fun s => sin (a*s)/(exp s-1)) 0
    (by positivity : 0 < 2*π)
  rw [mul_zero, smul_eq_mul, sine_transform ha] at he
  have ht' : 2*π*a = t := by unfold a; field_simp
  have hd : exp (π*a)^2 = exp t := by
    rw [← exp_nat_mul]
    push_cast
    rw [← ht', mul_assoc]
  have hc : cosh (π*a)/sinh (π*a) = 1+2/(exp t - 1) := by
    have hh : 0 < exp (π*a)^2 - 1 := by rw [hd]; exact sub_pos.mpr (one_lt_exp_iff.mpr ht)
    rw [cosh_eq, sinh_eq, exp_neg, ← hd]
    field_simp
    ring
  have hh (v : ℝ) : sin (a*(2*π*v))/(exp (2*π*v)-1) = sin (v*t)*occupation v := by
    rw [show a*(2*π*v) = v*t by rw [← ht']; ring]
    unfold occupation
    ring
  simp_rw [hh] at he
  unfold sineFactor at he
  rw [hc] at he
  unfold binetRemainder
  apply mul_left_cancel₀ pi_ne_zero
  rw [← mul_assoc, mul_comm π, he]
  have hd := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  unfold a
  field_simp

lemma binetRemainder_bound {t : ℝ} (ht : 0 < t) : |binetRemainder t| ≤ 1/2 := by
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  have h₁ : 1/(exp t-1) ≤ 1/t := one_div_le_one_div_of_le ht (by linarith [add_one_le_exp t])
  have h₂ : 1/t ≤ 1+1/(exp t-1) := by
    have he := add_one_le_exp (-t)
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at he
    field_simp
    linarith
  unfold binetRemainder
  rw [abs_le]
  constructor <;> linarith

lemma abelBinet_integrable {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    IntegrableOn (fun t => exp (-ε*t)*cos (a*t)*binetRemainder t) (Ioi 0) := by
  refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mul_const (1/2:ℝ)).mono'
    (Measurable.aestronglyMeasurable (by unfold binetRemainder; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul ((mul_le_mul_of_nonneg_left (abs_cos_le_one _) (exp_pos _).le).trans_eq
    (mul_one _)) (binetRemainder_bound ht) (abs_nonneg _) (exp_pos _).le

private lemma sine_laplace_int {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    IntegrableOn (fun t => exp (-ε*t)*sin (a*t)) (Ioi 0) := by
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) 0).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
  exact (mul_le_mul_of_nonneg_left (abs_sin_le_one _) (exp_pos _).le).trans_eq (mul_one _)

private lemma sine_cos_laplace {ε : ℝ} (hε : 0 < ε) (a v : ℝ) :
    (∫ t in Ioi 0, exp (-ε*t)*cos (a*t)*(sin (v*t)*occupation v)) =
    (v*occupation v)*((v^2+ε^2-a^2)/((v^2+ε^2-a^2)^2+(2*ε*a)^2)) := by
  have hh (t : ℝ) : exp (-ε*t)*cos (a*t)*(sin (v*t)*occupation v) =
      (exp (-ε*t)*sin ((v+a)*t)+exp (-ε*t)*sin ((v-a)*t))*(occupation v/2) := by
    rw [add_mul v, sub_mul, sin_add, sin_sub]
    ring
  simp_rw [hh]
  rw [integral_mul_const, integral_add (sine_laplace_int hε _) (sine_laplace_int hε _),
    (laplace_cis _ _ hε).1, (laplace_cis _ _ hε).1, ← binet_denominator,
    show (a-v)^2 = (v-a)^2 by ring, add_comm a v,
    add_comm ((v-a)^2), add_comm ((v+a)^2)]
  field_simp
  ring

lemma abelBinet_formula {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    abelBinet ε a = -2 * (∫ v in Ioi 0,
    (v*occupation v)*((v^2+ε^2-a^2)/((v^2+ε^2-a^2)^2+(2*ε*a)^2))) := by
  let F (t v : ℝ) := exp (-ε*t)*cos (a*t)*(sin (v*t)*occupation v)
  have ht : IntegrableOn (fun t => t * exp (-ε*t)) (Ioi 0) := by
    by_contra hn
    have he := linear_majorant hε
    rw [integral_undef hn] at he
    exact (by positivity : 0 < 1/ε^2).ne he
  have hv : IntegrableOn (fun v => v*occupation v) (Ioi 0) := by
    by_contra hn
    have he := planck_first
    rw [integral_undef hn] at he
    norm_num at he
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (ht.norm.mul_prod hv.norm).mono'
      (Measurable.aestronglyMeasurable (by unfold Function.uncurry F occupation; fun_prop)) ?_
    filter_upwards with p
    rcases p with ⟨t,v⟩
    simp only [Function.uncurry, F, Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (abs_cos_le_one _) (exp_pos _).le)
      (mul_le_mul_of_nonneg_right abs_sin_le_abs (abs_nonneg _))
      (by positivity) (by positivity)).trans_eq ?_
    rw [abs_mul]
    ring
  have he (t : ℝ) (ht : 0 < t) : exp (-ε*t)*cos (a*t)*binetRemainder t =
      2 * ∫ v in Ioi 0, F t v := by
    unfold F
    rw [← binetRemainder_sine ht, integral_const_mul]
    ring
  unfold abelBinet
  rw [setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul,
    integral_integral_swap hi]
  unfold F
  simp_rw [sine_cos_laplace hε, neg_mul]

end HawkingRadiation.Finite
