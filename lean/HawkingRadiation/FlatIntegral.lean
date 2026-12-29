import HawkingRadiation.FiniteLinear

/-! Evaluation of the flat comparison moment. -/
noncomputable section
namespace HawkingRadiation.Flat

open MeasureTheory Set Real Filter
open scoped Topology


/-- Laplace integral of the nonnegative cosine deficit. -/
private def laplace (a t u : ℝ) :=
  t * (exp (-t*u)*(1-cos (a*u)))

private lemma laplace_u {t : ℝ} (ht : 0 < t) (a : ℝ) :
    (∫ u in Ioi 0, laplace a t u) = a^2/(t^2+a^2) := by
  have he := (Finite.laplace_cis a t ht).2
  have hi : IntegrableOn (fun u => exp (-t*u)*cos (a*u)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (by positivity : 0 < t/(t^2+a^2)).ne he
  unfold laplace
  rw [integral_const_mul]
  simp_rw [mul_sub, mul_one]
  rw [integral_sub (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 0) hi, he,
      integral_exp_mul_Ioi (neg_lt_zero.mpr ht), mul_zero, exp_zero]
  field_simp
  ring

private lemma laplace_t {u : ℝ} (hu : 0 < u) (a : ℝ) :
    (∫ t in Ioi 0, laplace a t u) = (1-cos (a*u))/u^2 := by
  unfold laplace
  simp_rw [show ∀ t, -t*u = -u*t by intro t; ring, ← mul_assoc]
  rw [integral_mul_const, Finite.linear_majorant hu]
  ring

lemma cauchy {a : ℝ} (ha : 0 < a) :
    (∫ t in Ioi 0, a^2/(t^2+a^2)) = π*a/2 := by
  have he := integral_comp_mul_left_Ioi' (fun t => a^2/(t^2+a^2)) 0 ha
  rw [mul_zero, smul_eq_mul] at he
  rw [← he]
  have hx (x : ℝ) : a^2/((a*x)^2+a^2) = (1+x^2)⁻¹ := by
    field_simp
    ring
  simp_rw [hx]
  rw [integral_Ioi_inv_one_add_sq, arctan_zero]
  ring

private lemma laplace_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (Function.uncurry (laplace a))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable
    (by unfold Function.uncurry laplace; fun_prop))).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hh := laplace_u (show 0 < t from ht) a
    by_contra hn
    erw [integral_undef hn] at hh
    exact (by positivity : 0 < a^2/(t^2+a^2)).ne hh
  · have hi : IntegrableOn (fun t => a^2/(t^2+a^2)) (Ioi 0) := by
      by_contra hn
      have hh := cauchy ha
      rw [integral_undef hn] at hh
      exact (by positivity : 0 < π*a/2).ne hh
    refine hi.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    dsimp only [Function.uncurry]
    rw [← laplace_u ht a]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have ht' : 0 < t := ht
    have hc := sub_nonneg.mpr (cos_le_one (a*u))
    exact (Real.norm_of_nonneg (by unfold laplace; positivity : 0 ≤ laplace a t u)).symm

/-- The absolutely convergent cosine integral for a nonnegative frequency. -/
theorem cosine_deficit {a : ℝ} (ha : 0 ≤ a) :
    (∫ u in Ioi 0, (1-cos (a*u))/u^2) = π*a/2 := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rw [← cauchy ha]
  calc
    _ = ∫ u in Ioi 0, ∫ t in Ioi 0, laplace a t u :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hu => (laplace_t hu a).symm)
    _ = ∫ t in Ioi 0, ∫ u in Ioi 0, laplace a t u :=
      (integral_integral_swap (laplace_integrable ha)).symm
    _ = _ := setIntegral_congr_fun measurableSet_Ioi (fun _ ht => laplace_u ht a)

theorem cosine_deficit_integrable {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u => (1-cos (a*u))/u^2) (Ioi 0) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  have hi := (laplace_integrable ha).integral_prod_right
  refine hi.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact laplace_t hu a


/-- Triangular Fourier representation of the squared sinc deficit. -/
theorem sinc_representation {u : ℝ} (hu : 0 < u) :
    (∫ v in Ioc (0:ℝ) 1, (1-v)*(1-cos (2*v*u))) = (1-sinc u^2)/2 := by
  let F (v : ℝ) := v - v^2/2 - (1-v)*sin (2*v*u)/(2*u) + cos (2*v*u)/(4*u^2)
  have hd (v : ℝ) : HasDerivAt F ((1-v)*(1-cos (2*v*u))) v := by
    have hv := hasDerivAt_id' v
    have hw := (hv.const_mul 2).mul_const u
    have h := ((hv.sub ((hv.pow 2).div_const 2)).sub
      (((hv.const_sub 1).mul hw.sin).div_const (2*u))).add (hw.cos.div_const (4*u^2))
    convert h using 1
    field_simp
    ring
  have hc : Continuous (fun v => (1-v)*(1-cos (2*v*u))) := by fun_prop
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
      (hc.intervalIntegrable _ _)]
  unfold F
  simp only [mul_zero, mul_one, sub_self, zero_mul, sin_zero, cos_zero, cos_two_mul',
    sinc_of_ne_zero hu.ne', sin_sq]
  field_simp
  simp only [sin_sq]
  ring

private def triangle (v u : ℝ) := 6*(1-v)*((1-cos (2*v*u))/u^2)

private lemma triangle_u {v : ℝ} (hv : 0 ≤ v) :
    (∫ u in Ioi 0, triangle v u) = 6*π*v*(1-v) := by
  unfold triangle
  rw [integral_const_mul, cosine_deficit (by positivity : 0 ≤ 2*v)]
  ring

private lemma triangle_v {u : ℝ} (hu : 0 < u) :
    (∫ v in Ioc 0 1, triangle v u) = 3*(1-sinc u^2)/u^2 := by
  have h (v : ℝ) : triangle v u = (6/u^2)*((1-v)*(1-cos (2*v*u))) := by
    unfold triangle
    ring
  simp_rw [h]
  rw [integral_const_mul, sinc_representation hu]
  ring

private lemma triangle_integrable :
    Integrable (Function.uncurry triangle)
      ((volume.restrict (Ioc 0 1)).prod (volume.restrict (Ioi 0))) := by
  refine (integrable_prod_iff (Measurable.aestronglyMeasurable
    (by unfold Function.uncurry triangle; fun_prop))).2 ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact (cosine_deficit_integrable (mul_nonneg zero_le_two (le_of_lt hv.1))).const_mul (6*(1-v))
  · have hc : Continuous (fun v : ℝ => 6*π*v*(1-v)) := by fun_prop
    refine (hc.integrableOn_Icc (a := 0) (b := 1) |>.mono_set Ioc_subset_Icc_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    dsimp only [Function.uncurry]
    rw [← triangle_u (le_of_lt hv.1)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    have h₁ := sub_nonneg.mpr hv.2
    have h₂ := sub_nonneg.mpr (cos_le_one (2*v*u))
    exact (Real.norm_of_nonneg (by unfold triangle; positivity : 0 ≤ triangle v u)).symm

/-- The flat comparison integral converges absolutely at both ends. -/
theorem integrable_flat :
    IntegrableOn (fun u => 3*(1-Real.sinc u^2)/u^2) (Ioi 0) := by
  refine triangle_integrable.integral_prod_right.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact triangle_v hu

/-- The contribution per unit of exterior mass in the cold limit. -/
theorem integral_flat :
    (∫ u in Ioi (0 : ℝ), 3 * (1 - Real.sinc u ^ 2) / u ^ 2) = Real.pi := by
  calc
    _ = ∫ u in Ioi 0, ∫ v in Ioc 0 1, triangle v u :=
      setIntegral_congr_fun measurableSet_Ioi (fun _ hu => (triangle_v hu).symm)
    _ = ∫ v in Ioc 0 1, ∫ u in Ioi 0, triangle v u :=
      (integral_integral_swap triangle_integrable).symm
    _ = ∫ v in Ioc 0 1, 6*π*v*(1-v) :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ hv => triangle_u (le_of_lt hv.1))
    _ = π := by
      have hd (v : ℝ) : HasDerivAt (fun x => π*x^2*(3-2*x)) (6*π*v*(1-v)) v := by
        have h := hasDerivAt_id' v
        convert (((h.pow 2).const_mul π).mul ((h.const_mul 2).const_sub 3)) using 1
        dsimp only [Pi.pow_apply]
        ring
      have hc : Continuous (fun v : ℝ => 6*π*v*(1-v)) := by fun_prop
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
          (hc.intervalIntegrable _ _)]
      ring

end HawkingRadiation.Flat
