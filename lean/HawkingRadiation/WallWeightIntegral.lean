import HawkingRadiation.WallWeightPoisson

/-! # Integrating a positive logarithmic derivative on the heat side -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

/-- The antiderivative of a Laplace transform, normalized at a positive energy. -/
def strip (K : ℝ → ℝ) (a b t : ℝ) := (exp (-(a*t))-exp (-(b*t)))/t * K t

variable {K V : ℝ → ℝ} {a b x : ℝ}

theorem strip_nonneg (hp : ∀ t, 0 < t → 0 ≤ K t) (hab : a ≤ b) {t : ℝ} (ht : 0 < t) :
    0 ≤ strip K a b t :=
  mul_nonneg (div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr
    (neg_le_neg (mul_le_mul_of_nonneg_right hab ht.le)))) ht.le) (hp _ ht)

theorem strip_laplace (K : ℝ → ℝ) (a b x : ℝ) :
    laplace (strip K a b) x = ∫ t in Ioi 0, strip K (a+x) (b+x) t := by
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  simp only [strip,add_mul,neg_add,exp_add]
  ring

theorem strip_integral (hi : Transformable K)
    (hd : ∀ x, 0 < x → HasDerivAt V (laplace K x) x)
    (ha : 0 < a) (hab : a ≤ b) :
    IntegrableOn (strip K a b) (Ioi 0) ∧ (∫ t in Ioi 0, strip K a b t) = V b-V a := by
  let J (x t : ℝ) := exp (-(x*t))*K t
  have hh : Integrable (Function.uncurry J)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioi 0))) := by
    have hu := (integrableOn_const (C := (1:ℝ))
      (show volume (Ioc a b) ≠ ⊤ by rw [Real.volume_Ioc]; finiteness)).integrable.mul_prod (hi a ha)
    have he : Function.uncurry J = fun z : ℝ × ℝ =>
        exp (-((z.1-a)*z.2)) * (exp (-(a*z.2))*K z.2) := by
      funext z
      rw [← mul_assoc,← exp_add]
      unfold Function.uncurry J
      ring_nf
    rw [he]
    refine hu.mono ((Measurable.aestronglyMeasurable (by fun_prop)).mul
      (hi _ ha).aestronglyMeasurable.comp_snd) ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)] with z hz ht
    simp only [one_mul,norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    apply mul_le_of_le_one_left (by positivity)
    exact exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hz.1.le) (le_of_lt ht)))
  have he (t : ℝ) (ht : 0 < t) : (∫ x in Ioc a b, J x t) = strip K a b t := by
    have hx (x : ℝ) (_ : x ∈ uIcc a b) :
        HasDerivAt (fun z => exp (-(z*t))/(-t)) (exp (-(x*t))) x := by
      apply (((((hasDerivAt_id' x).mul_const t).neg).exp).div_const (-t)).congr_deriv
      simp only [Pi.neg_apply]
      field_simp
    unfold J strip
    rw [integral_mul_const,← intervalIntegral.integral_of_le hab,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hx (by
        exact (show Continuous (fun x => exp (-(x*t))) by fun_prop).intervalIntegrable _ _)]
    ring
  have hl : IntervalIntegrable (laplace K) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr hh.integral_prod_left
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx => hd x (ha.trans_le (show x ∈ Icc a b by rwa [uIcc_of_le hab] at hx).1)) hl
  have hw : (fun t => ∫ x in Ioc a b, J x t) =ᵐ[volume.restrict (Ioi 0)] strip K a b :=
    (ae_restrict_mem measurableSet_Ioi).mono he
  refine ⟨hh.integral_prod_right.congr hw,?_⟩
  rw [← integral_congr_ae hw,← integral_integral_swap hh,← ht,intervalIntegral.integral_of_le hab]
  rfl

theorem strip_vanish (hi : Transformable K)
    (hd : ∀ x, 0 < x → HasDerivAt V (laplace K x) x)
    (ha : 0 < a) (hab : a ≤ b) :
    Tendsto (fun n : ℕ => V (b+n)-V (a+n)) atTop (𝓝 0) := by
  let f (n : ℕ) (t : ℝ) := exp (-((n:ℝ)*t))*strip K a b t
  have hh (n : ℕ) : f n = strip K (a+n) (b+n) := by
    funext t
    unfold f strip
    simp only [add_mul,neg_add,exp_add]
    ring
  have hu (n : ℕ) := strip_integral hi hd (by positivity : 0 < a+n)
    (add_le_add_left hab (n:ℝ))
  have hl : Tendsto (fun n => ∫ t in Ioi 0, f n t) atTop
      (𝓝 (∫ _t in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun n => by rw [hh]; exact (hu n).1.aestronglyMeasurable)
      (strip_integral hi hd ha hab).1.norm ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht' : 0 < t := ht
      unfold f
      rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hu' := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const (show 0 < t from ht)))
    simpa [f,Function.comp_def] using hu'.mul_const (strip K a b t)
  rw [integral_zero] at hl
  exact hl.congr' (.of_forall fun n => by dsimp only; rw [hh,(hu n).2])

theorem strip_multiplier (hi : Transformable K)
    (hp : ∀ t, 0 < t → 0 ≤ K t)
    (hd : ∀ x, 0 < x → HasDerivAt V (laplace K x) x) (ha : 0 < a) :
    Multiplier (fun k => exp (V a-V (a+k^2))) := by
  have hu (n : ℕ) := strip_integral hi hd ha (le_add_of_nonneg_right (Nat.cast_nonneg n))
  have hm (n : ℕ) := finite_exponential (hu n).1
    (fun _ ht => strip_nonneg hp (le_add_of_nonneg_right (Nat.cast_nonneg n)) ht)
  apply Multiplier.limit hm
  intro k _
  have hx := strip_vanish hi hd ha (le_add_of_nonneg_right (sq_nonneg k))
  have hh := (continuous_exp.tendsto _).comp (hx.add_const (V a-V (a+k^2)))
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [Function.comp_apply,strip_laplace,(hu n).2,(strip_integral hi hd (by positivity : 0 < a+k^2)
      (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) (k^2))).2,add_right_comm a]
  ring_nf

/-- A positive inverse Laplace density for the negative log derivative
suffices for preservation of heat order. No representing measure for the
full multiplier is needed. -/
theorem Multiplier.of_log_derivative (hi : Transformable K)
    (hp : ∀ t, 0 < t → 0 ≤ K t)
    (hd : ∀ x, 0 < x → HasDerivAt V (laplace K x) x)
    (hz : Tendsto V (𝓝[>] 0) (𝓝 0)) :
    Multiplier (fun k => exp (-V (k^2))) := by
  let a (n : ℕ) := 1/(n+1:ℝ)
  have ha (n : ℕ) : 0 < a n := by unfold a; positivity
  have hc : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ht := hz.comp (show Tendsto a atTop (𝓝[>] 0) from
    tendsto_nhdsWithin_iff.mpr ⟨hc,.of_forall ha⟩)
  apply Multiplier.limit (fun n => strip_multiplier hi hp hd (ha n))
  intro k hk
  have hu := hc.add_const (k^2)
  rw [zero_add] at hu
  have hh := (continuous_exp.tendsto _).comp (ht.sub ((hd _ (sq_pos_of_pos hk)).continuousAt.tendsto.comp hu))
  rw [zero_sub] at hh
  exact hh

end HawkingRadiation.Heat
