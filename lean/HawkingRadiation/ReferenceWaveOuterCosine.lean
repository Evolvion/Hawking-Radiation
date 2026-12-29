import HawkingRadiation.ReferenceWaveOuterAB

/-! # The constant term in the cosine integral

A single integration by parts proves existence of the limit. To identify
it we average dilations against the exponential distribution. Their
differences are dominated by the absolute logarithm, whose exponential
moment is finite by differentiation of the gamma integral.
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

def cosinePart (x : ℝ) := 2*B x - log x

variable {x r : ℝ}

theorem dCosinePart (hx : 0 < x) :
    HasDerivAt cosinePart (-cos (2*x)/x) x := by
  apply (((dB hx).const_mul 2).fun_sub (hasDerivAt_log hx.ne')).congr_deriv
  rw [cos_two_mul',sin_sq]
  field_simp
  ring

private theorem convergence : ∃ c : ℝ, Tendsto cosinePart atTop (𝓝 c) := by
  let f (z : ℝ) := -sin (2*z)/(2*z^2)
  let g (z : ℝ) := cosinePart z + sin (2*z)/(2*z)
  have hi : IntegrableOn f (Ioi 1) := by
    apply Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
      (by norm_num : (0:ℝ) < 1)) (Measurable.aestronglyMeasurable (by unfold f; fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    have hp := zero_lt_one.trans (show 1 < z from hz)
    unfold f
    rw [Real.norm_eq_abs,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 2*z^2),rpow_neg hp.le,
      rpow_two]
    field_simp
    linarith only [abs_sin_le_one (2*z)]
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt g (f z) z := by
    have hh := (hasDerivAt_id' z).const_mul 2
    apply ((dCosinePart hz).fun_add (hh.sin.fun_div hh (by positivity))).congr_deriv
    unfold f
    field_simp
    ring
  have hh := intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id
  have hl : Tendsto (fun z : ℝ => sin (2*z)/(2*z)) atTop (𝓝 0) := by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_const_nhds.squeeze' (tendsto_inv_atTop_zero (𝕜 := ℝ))
      (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with z hz
    rw [abs_div,abs_of_pos (by positivity : 0 < 2*z)]
    field_simp
    linarith only [abs_sin_le_one (2*z)]
  refine ⟨_,((hh.add_const (g 1)).sub hl).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz
  rw [id,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := g) (f' := f) (by
      rw [uIcc_of_le hz.le]
      exact fun _ hx => hd _ (zero_lt_one.trans_le hx.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self))]
  unfold g
  ring

private theorem log_bound (hr : 0 < r) (hx : 0 < x) :
    |cosinePart (x*r)-cosinePart r| ≤ |log x| := by
  have hp := mul_pos hx hr
  have hh (a b : ℝ) (ha : 0 < a) (hb : a ≤ b) :
      |cosinePart b-cosinePart a| ≤ log b-log a := by
    apply compare hb
    intro z hz
    have h := ha.trans_le hz.1
    refine ⟨_,_,dCosinePart h,hasDerivAt_log h.ne',?_⟩
    rw [abs_div,abs_neg,abs_of_pos h,← one_div]
    exact div_le_div_of_nonneg_right (abs_cos_le_one _) h.le
  rcases le_total r (x*r) with h|h
  · have hu := hh r (x*r) hr h
    rw [log_mul hx.ne' hr.ne',add_sub_cancel_right] at hu
    exact hu.trans (le_abs_self _)
  have hu := hh (x*r) r hp h
  rw [abs_sub_comm,log_mul hx.ne' hr.ne'] at hu
  linarith only [hu,neg_le_abs (log x)]

private theorem gamma_log :
    (∫ x in Ioi 0, log x*exp (-x)) = -eulerMascheroniConstant := by
  have hh := (hasDerivAt_Gamma_of_pos (by norm_num : 0 < (↑(0:ℕ):ℝ)+1)).deriv
  rw [deriv_Gamma_nat] at hh
  norm_num at hh
  exact hh.symm

private theorem log_integrable :
    IntegrableOn (fun x => log x*exp (-x)) (Ioi 0) := by
  by_contra hn
  have hh := gamma_log
  rw [integral_undef hn] at hh
  linarith only [hh,one_half_lt_eulerMascheroniConstant]

private def kernel (x v : ℝ) := (1-cos (v*x))/v * exp (-x)

private theorem inner_eq (hr : 0 < r) (hx : 0 < x) :
    (∫ v in Ioc (0:ℝ) (2*r), kernel x v) = 2*B (x*r)*exp (-x) := by
  let f (z : ℝ) := 1/z*(1-cos (2*z))/2
  have hh := intervalIntegral.integral_comp_mul_left (a := 0) (b := 2*r) f
    (by positivity : x/2 ≠ 0)
  rw [mul_zero,show x/2*(2*r) = x*r by ring,smul_eq_mul] at hh
  have hi : B (x*r) = x/2*(∫ v in (0:ℝ)..2*r, f (x/2*v)) := by
    rw [hh,mul_inv_cancel_left₀ (by positivity)]
    rfl
  rw [hi,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_mul_const,intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*r)]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  have hp := hv.1
  dsimp only [kernel,f]
  rw [show 2*(x/2*v) = v*x by ring]
  field_simp

private theorem outer_eq {v : ℝ} (hv : 0 < v) :
    (∫ x in Ioi 0, kernel x v) = v / (1+v^2) := by
  have he := (Finite.laplace_cis v 1 zero_lt_one).2
  simp only [neg_mul,one_mul,one_pow] at he
  have hi : IntegrableOn (fun x => exp (-x)*cos (v*x)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (by positivity : 0 < 1/(1+v^2)).ne he
  have hx (x : ℝ) : kernel x v = (exp (-x)-exp (-x)*cos (v*x))/v := by
    unfold kernel; ring
  simp_rw [hx]
  rw [integral_div,integral_sub (integrableOn_exp_neg_Ioi 0) hi,he,integral_exp_neg_Ioi,
    neg_zero,exp_zero]
  field_simp
  ring

private theorem kernel_integrable (r : ℝ) :
    Integrable (Function.uncurry kernel)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioc 0 (2*r)))) := by
  have hi : IntegrableOn (fun x => x*exp (-x)) (Ioi 0) := by
    by_contra hn
    have hh := Finite.linear_majorant zero_lt_one
    simp only [neg_mul,one_mul] at hh
    rw [integral_undef hn] at hh
    norm_num at hh
  have hj : IntegrableOn (fun _ => (1:ℝ)) (Ioc (0:ℝ) (2*r)) :=
    integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  apply (hi.mul_prod hj).mono'
    (Measurable.aestronglyMeasurable (by unfold Function.uncurry kernel; fun_prop))
  have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} := measurableSet_Ioi.prod measurableSet_Ioi
  have hp : ∀ᵐ p ∂(volume.restrict (Ioi (0:ℝ))).prod (volume.restrict (Ioc 0 (2*r))),
      0 < p.1 ∧ 0 < p.2 := by
    apply (Measure.ae_prod_iff_ae_ae hm).mpr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    exact ⟨hx,hv.1⟩
  filter_upwards [hp] with p hp'
  rcases p with ⟨x,v⟩
  have hx : 0 < x := hp'.1
  have hv : 0 < v := hp'.2
  dsimp only [Function.uncurry,kernel]
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (exp_pos _),mul_one]
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  rw [abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm x,abs_sub_comm]
  exact cos_linear (mul_pos hv hx).le

private theorem transform (hr : 0 < r) :
    IntegrableOn (fun x => 2*B (x*r)*exp (-x)) (Ioi 0) ∧
    (∫ x in Ioi 0, 2*B (x*r)*exp (-x)) = log (1+(2*r)^2)/2 := by
  have hh := kernel_integrable r
  have he : (fun x => ∫ v in Ioc (0:ℝ) (2*r), kernel x v) =ᵐ[volume.restrict (Ioi 0)]
      (fun x => 2*B (x*r)*exp (-x)) :=
    ae_restrict_of_forall_mem measurableSet_Ioi fun _ hx => inner_eq hr hx
  refine ⟨hh.integral_prod_left.congr he,?_⟩
  rw [← integral_congr_ae he,integral_integral_swap hh]
  have hc : Continuous (fun v : ℝ => v/(1+v^2)) := by fun_prop (disch := intro x; positivity)
  have hd (v : ℝ) : HasDerivAt (fun z => log (1+z^2)/2) (v/(1+v^2)) v := by
    apply (((((hasDerivAt_id' v).fun_pow 2).const_add 1).log (by positivity)).div_const 2).congr_deriv
    norm_num
    ring
  rw [setIntegral_congr_fun measurableSet_Ioc (fun v hv => outer_eq hv.1),
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*r),
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  norm_num

private def gap (r x : ℝ) := (cosinePart (x*r)-cosinePart r)*exp (-x)

private theorem average_limit :
    Tendsto (fun r => ∫ x in Ioi 0, gap r x) atTop (𝓝 0) := by
  obtain ⟨c,hc⟩ := convergence
  have hh : Tendsto (fun r => ∫ x in Ioi 0, gap r x) atTop
      (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |log x*exp (-x)|)
      ?_ ?_ log_integrable.abs ?_
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      have hh : ContinuousOn (fun x => B (x*r)) (Ioi 0) :=
        B_cont.comp (by fun_prop) (fun x hx => (mul_pos hx hr).le)
      have hl : ContinuousOn (fun x => log (x*r)) (Ioi (0:ℝ)) :=
        (continuousOn_id.mul continuousOn_const).log (fun _ hx => (mul_pos hx hr).ne')
      exact ((((continuousOn_const.mul hh).sub hl).sub continuousOn_const).mul
        (by fun_prop : ContinuousOn (fun x : ℝ => exp (-x)) (Ioi 0))).aestronglyMeasurable
          measurableSet_Ioi
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      rw [Real.norm_eq_abs,gap,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (log_bound hr hx) (exp_pos _).le
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hu := ((hc.comp (tendsto_id.const_mul_atTop (show 0 < x from hx))).sub hc).mul_const (exp (-x))
    rw [sub_self,zero_mul] at hu
    exact hu
  simpa only [integral_zero] using hh

private theorem average_eq (hr : 0 < r) :
    (∫ x in Ioi 0, gap r x) =
      log (4+r⁻¹^2)/2 + eulerMascheroniConstant - cosinePart r := by
  have he : (∫ x in Ioi 0, gap r x) =
      ∫ x in Ioi 0, (2*B (x*r)*exp (-x)-log x*exp (-x))-(log r+cosinePart r)*exp (-x) := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    dsimp only [gap,cosinePart]
    rw [log_mul (show 0 < x from hx).ne' hr.ne']
    ring
  obtain ⟨hi,ht⟩ := transform hr
  have hj : IntegrableOn (fun x => 2*B (x*r)*exp (-x)-log x*exp (-x)) (Ioi 0) :=
    hi.sub log_integrable
  rw [he,integral_sub hj ((integrableOn_exp_neg_Ioi 0).const_mul _),
    integral_sub hi log_integrable,ht,gamma_log,integral_const_mul,integral_exp_neg_Ioi,
    neg_zero,exp_zero,show 1+(2*r)^2=(4+r⁻¹^2)*r^2 by field_simp; ring,
    log_mul (by positivity) (by positivity),log_pow]
  norm_num
  ring

theorem B_limit : Tendsto cosinePart atTop (𝓝 (eulerMascheroniConstant + log 2)) := by
  have hh := ((((tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2).const_add 4).log
    (by norm_num)).div_const 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero,
    show (4:ℝ) = 2^2 by norm_num,log_pow] at hh
  norm_num at hh
  have hl := (hh.const_add eulerMascheroniConstant).sub average_limit
  rw [sub_zero] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
  rw [average_eq hr]
  ring_nf

theorem B_sublinear : Tendsto (fun r => B r / r) atTop (𝓝 0) := by
  have hx := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_log_atTop
  have hy : Tendsto (fun r => log r/r) atTop (𝓝 0) := by
    apply hx.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [Function.comp_apply,pow_one,exp_neg,exp_log hr,div_eq_mul_inv]
  have hh := ((B_limit.div_atTop tendsto_id).add hy).div_const 2
  rw [zero_add,zero_div] at hh
  apply hh.congr'
  filter_upwards with r
  rw [id]
  unfold cosinePart
  ring

end HawkingRadiation.ReferenceWave.Outer
