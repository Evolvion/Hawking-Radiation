import HawkingRadiation.FiniteRiccati
import HawkingRadiation.FiniteThermal
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-! Sine and cosine transforms of the charged throat. -/
noncomputable section
namespace HawkingRadiation.Finite

open MeasureTheory Set Real Filter
open scoped Topology

private lemma exp_sum {t : ℝ} (ht : 0 < t) (u : ℝ) :
    (∑' j : ℕ, exp (-((j:ℝ)+1)*t)*u) = u/(exp t - 1) := by
  have he (j : ℕ) : exp (-((j:ℝ)+1)*t) = exp (-t) * exp (-t)^j := by
    rw [← exp_nat_mul, ← exp_add]
    ring_nf
  have hs := hasSum_geometric_of_lt_one (exp_pos (-t)).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr ht))
  simp_rw [he, tsum_mul_right, tsum_mul_left, hs.tsum_eq]
  rw [exp_neg]
  have h := sub_pos.mpr (one_lt_exp_iff.mpr ht)
  field_simp

lemma linear_majorant {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi 0, t * exp (-r*t)) = 1/r^2 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (by norm_num) hr
  rw [show (2:ℝ) = ↑(1:ℕ)+1 by norm_num, Gamma_nat_eq_factorial] at h
  norm_num [div_pow] at h
  simpa only [neg_mul, one_div] using h

/-- Interchange for either kernel, using only linear growth at zero. -/
private theorem planck_transform {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hf : ∀ t > 0, |f t| ≤ C*t) :
    (∫ t in Ioi 0, f t/(exp t - 1)) =
      ∑' j : ℕ, ∫ t in Ioi 0, exp (-((j:ℝ)+1)*t)*f t := by
  let F (j : ℕ) (t : ℝ) := exp (-((j:ℝ)+1)*t)*f t
  let G (j : ℕ) (t : ℝ) := C*(t*exp (-((j:ℝ)+1)*t))
  have hg (j : ℕ) : IntegrableOn (G j) (Ioi 0) := by
    apply Integrable.const_mul
    by_contra hn
    have hh := linear_majorant (by positivity : 0 < (j:ℝ)+1)
    rw [integral_undef hn] at hh
    exact (by positivity : 0 < 1/((j:ℝ)+1)^2).ne hh
  have hfg (j : ℕ) : ∀ᵐ t ∂volume.restrict (Ioi 0), ‖F j t‖ ≤ G j t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    unfold F G
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (hf t ht) (exp_pos _).le).trans_eq (by ring)
  have hi (j : ℕ) : IntegrableOn (F j) (Ioi 0) :=
    (hg j).mono' (Measurable.aestronglyMeasurable (by unfold F; fun_prop)) (hfg j)
  have hs : Summable (fun j => ∫ t in Ioi 0, ‖F j t‖) := by
    have hx : Summable (fun j : ℕ => 1/((j:ℝ)+1)^2) := by
      simpa using (summable_nat_add_iff 1).2 hasSum_zeta_two.summable
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg (fun _ => norm_nonneg _))
      (fun j => ?_) (hx.mul_left C)
    refine (integral_mono_ae (hi j).norm (hg j) (hfg j)).trans_eq ?_
    unfold G
    rw [integral_const_mul, linear_majorant (by positivity : 0 < (j:ℝ)+1)]
  rw [integral_tsum_of_summable_integral_norm hi hs]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun t ht => (exp_sum ht (f t)).symm

lemma laplace_cis (a r : ℝ) (hr : 0 < r) :
    (∫ t in Ioi 0, exp (-r*t)*sin (a*t)) = a/(r^2+a^2) ∧
    (∫ t in Ioi 0, exp (-r*t)*cos (a*t)) = r/(r^2+a^2) := by
  let z : ℂ := -↑r + a*Complex.I
  have hz : z.re < 0 := by simp [z, hr]
  have hi := integrableOn_exp_mul_complex_Ioi hz 0
  have h₁ := integral_im hi
  have h₂ := integral_re hi
  rw [integral_exp_mul_complex_Ioi hz] at h₁ h₂
  norm_num [RCLike.im_to_complex, RCLike.re_to_complex, Complex.exp_im, Complex.exp_re,
    neg_div, one_div, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, z, pow_two] at h₁ h₂
  constructor
  · simpa [pow_two] using h₁
  · simpa [pow_two] using h₂

/-- The absolutely convergent real series for the finite cosine term. -/
def cosineSeries (a : ℝ) :=
  ∑' j : ℕ, a^2 / (((j:ℝ)+1)*(((j:ℝ)+1)^2+a^2))

theorem cosine_transform (a : ℝ) :
    (∫ t in Ioi 0, (1-cos (a*t))/(exp t-1)) = cosineSeries a := by
  have hb (t : ℝ) (ht : 0 < t) : |1-cos (a*t)| ≤ |a| * t := by
    simpa [abs_mul, abs_of_pos ht] using abs_cos_sub_cos_le 0 (a*t)
  rw [planck_transform (f := fun t => 1-cos (a*t)) (by fun_prop) hb]
  apply tsum_congr
  intro j
  have hr : 0 < (j:ℝ)+1 := by positivity
  have h₁ := (laplace_cis a _ hr).2
  have hp : IntegrableOn (fun t => exp (-((j:ℝ)+1)*t)*cos (a*t)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at h₁
    exact (by positivity : 0 < ((j:ℝ)+1)/(((j:ℝ)+1)^2+a^2)).ne h₁
  simp_rw [mul_sub, mul_one]
  rw [integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hr) 0) hp,
    h₁, integral_exp_mul_Ioi (neg_lt_zero.mpr hr)]
  rw [mul_zero, exp_zero]
  field_simp
  ring

theorem sine_transform_sum (a : ℝ) :
    (∫ t in Ioi 0, sin (a*t)/(exp t-1)) =
      ∑' j : ℕ, a/(((j:ℝ)+1)^2+a^2) := by
  have hb (t : ℝ) (ht : 0 < t) : |sin (a*t)| ≤ |a| * t := by
    simpa [abs_mul, abs_of_pos ht] using (abs_sin_le_abs (x := a*t))
  rw [planck_transform (f := fun t => sin (a*t)) (by fun_prop) hb]
  exact tsum_congr (fun _ => (laplace_cis _ _ (by positivity)).1)


open Complex in
private lemma cotangent_pair (a n : ℝ) (hn : 0 < n) :
    1/(a*I-(n:ℂ)) + 1/(a*I+(n:ℂ)) =
      (-2*I)*↑(a/(n^2+a^2)) := by
  have hp : a*I+(n:ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hn.ne'] at this
  have hm : a*I-(n:ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp [hn.ne'] at this
  have he : a^2+n^2 ≠ (0:ℝ) := by positivity
  have hd : (n:ℂ)^2+(a:ℂ)^2 ≠ 0 := by
    rw [← ofReal_pow, ← ofReal_pow, ← ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by rwa [add_comm])
  push_cast
  field_simp
  ring_nf
  simp

open Complex in
/-- The subtracted sine transform is the closed coth expression S. -/
theorem sine_transform {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, Real.sin (a*t)/(Real.exp t-1)) = sineFactor a := by
  rw [sine_transform_sum]
  have hi : ((a:ℂ)*I).im > 0 := by simpa using ha
  have hp := cot_series_rep' (UpperHalfPlane.coe_mem_integerComplement ⟨_, hi⟩)
  have he : (π:ℂ) * cot (π*(a*I)) - 1/(a*I) =
      (-2*I)*↑(sineFactor a) := by
    unfold sineFactor
    rw [Complex.cot_eq_cos_div_sin, ← mul_assoc, sin_mul_I, cos_mul_I]
    push_cast
    rw [div_mul_eq_div_div, div_mul_eq_div_div]
    simp only [div_eq_mul_inv, inv_I]
    ring
  have h : (π:ℂ) * cot (π*(a*I)) - 1/(a*I) =
      (-2*I)*Complex.ofReal (∑' j : ℕ, a/(((j:ℝ)+1)^2+a^2)) := by
    rw [ofReal_tsum, ← tsum_mul_left]
    refine hp.trans (tsum_congr fun j => ?_)
    simpa using cotangent_pair a (j+1) (by positivity)
  have hn : (-2*I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) I_ne_zero
  exact ofReal_injective (mul_left_cancel₀ hn (h.symm.trans he))


private lemma unit_planck_integrable :
    IntegrableOn (fun t => t/(exp t-1)) (Ioi 0) := by
  have hb (t : ℝ) (ht : 0 < t) : |t| ≤ 1*t := by simp [abs_of_pos ht]
  have he := planck_transform (f := fun t => t) measurable_id hb
  have ht (j : ℕ) : (∫ t in Ioi 0, exp (-((j:ℝ)+1)*t)*t) = 1/((j:ℝ)+1)^2 := by
    simpa only [mul_comm] using linear_majorant (by positivity : 0 < (j:ℝ)+1)
  have hz : HasSum (fun j : ℕ => 1/((j:ℝ)+1)^2) (π^2/6) := by
    simpa using (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  simp_rw [ht, hz.tsum_eq] at he
  by_contra hn
  rw [integral_undef hn] at he
  exact (by positivity : 0 < π^2/6).ne he

private lemma kernel_integrable {f : ℝ → ℝ} (hm : Measurable f) {C : ℝ}
    (hf : ∀ t > 0, |f t| ≤ C*t) :
    IntegrableOn (fun t => f t/(exp t-1)) (Ioi 0) := by
  apply (unit_planck_integrable.const_mul C).mono'
    (Measurable.aestronglyMeasurable (by fun_prop))
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < t from ht))
  rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos he, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hf t ht) he.le

theorem cosine_integrable (a : ℝ) :
    IntegrableOn (fun t => (1-cos (a*t))/(exp t-1)) (Ioi 0) := by
  apply kernel_integrable (C := |a|) (by fun_prop)
  intro t ht
  simpa [abs_mul, abs_of_pos ht] using abs_cos_sub_cos_le 0 (a*t)

theorem sine_integrable (a : ℝ) :
    IntegrableOn (fun t => sin (a*t)/(exp t-1)) (Ioi 0) := by
  apply kernel_integrable (C := |a|) (by fun_prop)
  intro t ht
  simpa [abs_mul, abs_of_pos ht] using (abs_sin_le_abs (x := a*t))

end HawkingRadiation.Finite
