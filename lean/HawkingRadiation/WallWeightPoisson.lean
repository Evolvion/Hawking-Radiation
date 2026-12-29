import HawkingRadiation.ColdWallData

/-! # Exponentials of finite positive jump integrals -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

/- A finite Gaussian mixture preserves the positive damping inequalities.
The total mass need not be one. -/

variable {K f : ℝ → ℝ} {a : ℝ}

theorem finite_mix (hf : Positive f) (hi : IntegrableOn K (Ioi 0))
    (hp : ∀ t, 0 < t → 0 ≤ K t) :
    Positive (fun k => f k * laplace K (k^2)) := by
  intro u hu
  let J (k t : ℝ) := f k * exp (-u*k^2) * K t * exp (-(k^2*t))
  have hg := (hf u hu).1.integrable
  have hj : Integrable (Function.uncurry J)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
    refine (hg.mul_prod hi).mono ?_ ?_
    · exact (hg.mul_prod hi).aestronglyMeasurable.mul
        (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)] with z hz
    have ht : 0 < z.2 := hz
    simp only [Function.uncurry,J,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_right (by positivity)
      (exp_le_one_iff.mpr (by exact neg_nonpos.mpr (by positivity)))
  have he (k : ℝ) :
      f k * laplace K (k^2) * exp (-u*k^2) = ∫ t in Ioi 0, J k t := by
    have hh (t : ℝ) : J k t = f k*exp (-u*k^2)*(exp (-(k^2*t))*K t) := by
      unfold J; ring
    simp_rw [hh,integral_const_mul,laplace]
    ring
  simp_rw [he]
  refine ⟨hj.integral_prod_left,?_⟩
  rw [integral_integral_swap hj]
  apply setIntegral_nonneg measurableSet_Ioi
  intro t ht
  have hh (k : ℝ) : J k t = K t*(f k*exp (-(u+t)*k^2)) := by
    unfold J
    rw [mul_right_comm _ (K t),mul_assoc (f k),← exp_add]
    ring_nf
  simp_rw [hh,integral_const_mul]
  exact mul_nonneg (hp t ht) (hf _ (add_pos hu ht)).2

theorem finite_range (hi : IntegrableOn K (Ioi 0)) (hp : ∀ t, 0 < t → 0 ≤ K t)
    {x : ℝ} (hx : 0 ≤ x) :
    laplace K x ∈ Icc 0 (∫ t in Ioi 0, K t) := by
  have he (t : ℝ) (ht : 0 < t) : exp (-(x*t))*K t ≤ K t :=
    mul_le_of_le_one_left (hp _ ht) (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hh : IntegrableOn (fun t => exp (-(x*t))*K t) (Ioi 0) := by
    refine hi.mono' ((Measurable.aestronglyMeasurable (by fun_prop)).mul hi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hp _ ht))]
    exact he _ ht
  exact ⟨setIntegral_nonneg measurableSet_Ioi (fun _ ht => mul_nonneg (exp_pos _).le (hp _ ht)),
    setIntegral_mono_on hh hi measurableSet_Ioi he⟩

theorem finite_step (hi : IntegrableOn K (Ioi 0)) (hp : ∀ t, 0 < t → 0 ≤ K t)
    (ha : 0 < a) (hm : (∫ t in Ioi 0, K t) ≤ a) :
    Multiplier (fun k => 1+(laplace K (k^2)-(∫ t in Ioi 0, K t))/a) := by
  refine ⟨?_,?_⟩
  · intro k _
    have hh := finite_range hi hp (sq_nonneg k)
    constructor <;> field_simp <;> linarith only [hh.1,hh.2,hm]
  intro f hf
  have hu := hf.mix (finite_mix hf hi hp) (sub_nonneg.mpr ((div_le_one ha).mpr hm))
    (by positivity : 0 ≤ 1/a)
  convert hu using 1
  funext k
  ring

theorem Multiplier.natPow {m : ℝ → ℝ} (hm : Multiplier m) (n : ℕ) :
    Multiplier (fun k => m k ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using Multiplier.one
  | succ n ih => simpa only [pow_succ] using ih.mul hm

theorem finite_exponential (hi : IntegrableOn K (Ioi 0)) (hp : ∀ t, 0 < t → 0 ≤ K t) :
    Multiplier (fun k => exp (laplace K (k^2)-(∫ t in Ioi 0, K t))) := by
  obtain ⟨j,hj⟩ := exists_nat_gt (max 0 (∫ t in Ioi 0, K t))
  have hm (n : ℕ) := (finite_step hi hp ((le_max_left _ _).trans_lt
    (hj.trans_le (show (j:ℝ) ≤ ((n+j:ℕ):ℝ) by simp)))
      ((le_max_right _ _).trans (hj.le.trans (by simp)))).natPow (n+j)
  apply Multiplier.limit hm
  intro k _
  exact (Real.tendsto_one_add_div_pow_exp _).comp (tendsto_add_atTop_nat j)

end HawkingRadiation.Heat
