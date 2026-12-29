import HawkingRadiation.ReferenceWaveTransformPrimitive

/-! # Evaluation of the quadratic integral for a unit thermal kernel -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Osc
open HawkingRadiation.Finite HawkingRadiation.Uniform
variable {a v : ℝ}

theorem log_small (n : ℕ) :
    Tendsto (fun v => logPlanck v^n*v) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  let f (v : ℝ) := 1-exp (-v)
  have he : Tendsto (fun v => f v/v) (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hu := ((((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1).tendsto_slope_zero_right)
    norm_num at hu
    apply hu.congr'
    filter_upwards with x
    unfold f
    ring
  have hh : Tendsto f (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hp : Continuous f := by unfold f; fun_prop
      simpa only [show f 0 = 0 by simp [f]] using
        (hp.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))
  have hl := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hh)
  have hu := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp hl).div he one_ne_zero
  rw [zero_div] at hu
  apply hu.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (show 0 < x from hx)))
  simp only [Function.comp_apply,Pi.div_apply,neg_neg,f,exp_log hp,logPlanck]
  field_simp

theorem primitive_bound (a : ℝ) (hv : 0 < v) :
    ‖primitive a v‖ ≤ |a| *(logPlanck v^2*v)+2*|a| *(logPlanck v*v) := by
  have hx := tail_bound a hv
  have hp := logPlanck_nonneg hv
  have hz := wave_shift (-a) hv
  rw [abs_neg] at hz
  unfold primitive
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,norm_mul,norm_pow,show ‖(2:ℂ)‖ = 2 by simp]
  exact (add_le_add (mul_le_mul hz (pow_le_pow_left₀ (norm_nonneg _) hx 2)
    (sq_nonneg _) (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_left hx (by norm_num))
      (front_bound a hv).2 (norm_nonneg _) (by positivity))).trans_eq (by ring)

theorem primitive_zero (a : ℝ) : ContinuousWithinAt (primitive a) (Ici 0) 0 := by
  rw [← continuousWithinAt_Ioi_iff_Ici]
  have hh := ((log_small 2).const_mul |a|).add ((log_small 1).const_mul (2*|a|))
  simp only [pow_one,mul_zero,zero_add] at hh
  have he : primitive a 0 = 0 := by simp [primitive,front,wave]
  rw [ContinuousWithinAt,he]
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact primitive_bound a hx

theorem primitive_top (a : ℝ) : Tendsto (primitive a) atTop (𝓝 0) := by
  have hh := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul (4*|a|)
  simp only [pow_one,mul_zero] at hh
  have hz := hh.add hh
  rw [zero_add] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [eventually_ge_atTop (5:ℝ)] with x hx
  have hp : 0 < x := by linarith
  have ht := logPlanck_tail hx
  have hc : logPlanck x ≤ 2 := ht.trans
    (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr hp.le)])
  have hu : logPlanck x^2 ≤ 4*exp (-x) := by
    nlinarith only [ht,hc,logPlanck_nonneg hp]
  have hv := mul_le_mul_of_nonneg_left ht (show 0 ≤ |a| *x by positivity)
  have hw := mul_le_mul_of_nonneg_left hu (show 0 ≤ |a| *x by positivity)
  exact (primitive_bound a hp).trans (by linarith only [hv,hw,show 0 ≤ |a| *x*exp (-x) by positivity])

def tilted (a v : ℝ) := 2*(unit v:ℂ)*wave a v*front a v

theorem tilted_re (a : ℝ) (hv : 0 < v) : (tilted a v).re = Z unit a v := by
  have hi := ((intervalIntegrable_iff_integrableOn_Ioc_of_le hv.le).mp
    (front_bound a hv).1).const_mul (2*(unit v:ℂ)*wave a v)
  have hh := integral_re hi
  simp only [RCLike.re_to_complex,integral_const_mul] at hh
  rw [tilted,front,intervalIntegral.integral_of_le hv.le,← hh,Z,
    intervalIntegral.integral_of_le hv.le,← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro u _
  dsimp only
  rw [show 2*(unit v:ℂ)*wave a v*((unit u:ℂ)*(1-wave a u)) =
    2*(unit v:ℂ)*((unit u:ℂ)*(wave a v-wave a v*wave a u)) by ring,wave_mul]
  simp [wave_re]

theorem unit_integrable : IntegrableOn (fun x => x*unit x) (Ioi 0) := by
  by_contra hn
  have hh := integral_comp_mul_left_Ioi' (fun x => x*unit x) 0
    (by positivity : 0 < 2*π)
  rw [mul_zero,integral_undef hn] at hh
  simp only [smul_eq_mul,unit,show (fun x => 2*π*x*(1/(exp (2*π*x)-1))) =
    fun x => 2*π*(x*occupation x) by funext x; unfold occupation; ring] at hh
  rw [integral_const_mul,planck_first] at hh
  exact (by positivity : 0 < 2*π*(2*π*(1/24))).ne' hh

theorem tilted_integrable (a : ℝ) : IntegrableOn (tilted a) (Ioi 0) := by
  have hc : ContinuousOn (tilted a) (Ioi 0) := by
    intro x hx
    have hu := Complex.continuous_ofReal.continuousAt.comp (unitKernel.cont hx)
    exact (((continuousAt_const.mul hu).mul (wave_cont a).continuousAt).mul
      (dfront a hx).continuousAt).continuousWithinAt
  refine (unit_integrable.const_mul (2*|a|)).mono'
    (hc.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp := (unitKernel.bound x hx).1
  unfold tilted
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hp,
    wave_abs,mul_one,show ‖(2:ℂ)‖=2 by simp]
  exact (mul_le_mul_of_nonneg_left (front_bound a hx).2 (by positivity)).trans_eq (by ring)

theorem Z_unit (ha : 0 < a) :
    IntegrableOn (Z unit a) (Ioi 0) ∧ (∫ v in Ioi (0:ℝ), Z unit a v) = 2*riccatiLimit a := by
  have hi := tilted_integrable a
  have hj := quadratic_integrable ha
  have he : primitive a 0 = 0 := by simp [primitive,front,wave]
  have hh := integral_Ioi_of_hasDerivAt_of_tendsto (primitive_zero a)
    (fun _ hx => dprimitive a hx) (hi.sub hj) (primitive_top a)
  erw [integral_sub hi hj,he,sub_zero,sub_eq_zero] at hh
  constructor
  · exact hi.re.congr ((ae_restrict_mem measurableSet_Ioi).mono fun _ hx => tilted_re a hx)
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ hx => (tilted_re a hx).symm)]
  have hu := integral_re hi
  simp only [RCLike.re_to_complex] at hu
  rw [hu,hh]
  have hs : (∫ v in Ioi (0:ℝ), pole a*wave a v*(linearProfile (pole a) v)^2).re/2 =
      riccatiLimit a := riccati_integral ha
  linarith only [hs]

end HawkingRadiation.ReferenceWave.Osc
