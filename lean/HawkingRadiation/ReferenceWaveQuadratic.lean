import HawkingRadiation.ReferenceWaveTransformBounds
import HawkingRadiation.ReferenceWaveTransformValue

/-! # Evaluation for the two kernels by dilation

At each finite endpoint the scaled thermal kernels converge by dominated
convergence. The uniform oscillatory estimate then permits the second
endpoint to go to infinity.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Osc
open HawkingRadiation.Finite

def scaled (β v : ℝ) := β*unit (β*v)
variable {β c r v : ℝ}

theorem scaledKernel (hβ : 0 < β) : Kernel (scaled β) where
  bound x hx := by
    have hh := unitKernel.bound _ (mul_pos hβ hx)
    exact ⟨mul_nonneg hβ.le hh.1,(mul_le_mul_of_nonneg_left hh.2 hβ.le).trans_eq (by field_simp)⟩
  diff x hx := by
    obtain ⟨d,hd,hb⟩ := unitKernel.diff _ (mul_pos hβ hx)
    refine ⟨_,(hd.comp x ((hasDerivAt_id' x).const_mul β)).const_mul β,?_⟩
    rw [mul_one,abs_mul,abs_mul,abs_of_pos hβ]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hβ.le) hβ.le).trans_eq
      (by field_simp)

theorem Z_dilate (hβ : 0 < β) (c v : ℝ) :
    Z (scaled β) c v = β*Z unit (c/β) (β*v) := by
  let f (u : ℝ) := unit u*(cos (c/β*(β*v))-cos (c/β*(β*v+u)))
  have he : (∫ u in (0:ℝ)..v, scaled β u*(cos (c*v)-cos (c*(v+u)))) =
      ∫ u in (0:ℝ)..(β*v), f u := by
    have hh (u : ℝ) : scaled β u*(cos (c*v)-cos (c*(v+u))) = β*f (β*u) := by
      unfold scaled f
      rw [← mul_add,show c/β*(β*v) = c*v by field_simp,
        show c/β*(β*(v+u)) = c*(v+u) by field_simp]
      ring
    simp_rw [hh]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_mul_left _ hβ.ne',
      smul_eq_mul,mul_zero,mul_inv_cancel_left₀ hβ.ne']
  rw [Z,he,Z,scaled]
  unfold f
  ring

theorem Z_scaled (hβ : 0 < β) (hc : 0 < c) :
    IntegrableOn (Z (scaled β) c) (Ioi 0) ∧
    (∫ v in Ioi (0:ℝ), Z (scaled β) c v) = 2*riccatiLimit (c/β) := by
  have he : (∫ v in Ioi (0:ℝ), Z (scaled β) c v) = 2*riccatiLimit (c/β) := by
    simp_rw [Z_dilate hβ]
    rw [integral_const_mul,← smul_eq_mul,integral_comp_mul_left_Ioi' _ _ hβ,mul_zero,
      (Z_unit (div_pos hc hβ)).2]
  refine ⟨?_,he⟩
  by_contra hn
  have hp := quadratic_pos (div_pos hc hβ)
  rw [integral_undef hn] at he
  linarith

theorem scaled_limit (hv : 0 < v) :
    Tendsto (fun β => scaled β v) (𝓝[>] (0:ℝ)) (𝓝 (1/v)) := by
  have hd := (((hasDerivAt_id' (0:ℝ)).mul_const v).exp).tendsto_slope_zero_right
  norm_num at hd
  apply (tendsto_const_nhds.div hd hv.ne').congr'
  filter_upwards with β
  simp only [scaled,unit,Pi.div_apply,one_div,mul_inv_rev,inv_inv]
  ring

theorem Z_limit (hv : 0 < v) (c : ℝ) :
    Tendsto (fun β => Z (scaled β) c v) (𝓝[>] (0:ℝ)) (𝓝 (Z (fun x => 1/x) c v)) := by
  unfold Z
  simp_rw [intervalIntegral.integral_of_le hv.le]
  refine ((scaled_limit hv).const_mul 2).mul ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => |c|) ?_ ?_
    (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)) ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    have hc : ContinuousOn (scaled β) (Ioc 0 v) :=
      fun _ hu => ((scaledKernel hβ).cont hu.1).continuousWithinAt
    exact (hc.mul (by fun_prop)).aestronglyMeasurable measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    refine (scaledKernel hβ).multiply hu.1 ((abs_cos_sub_cos_le _ _).trans_eq ?_)
    rw [mul_add,sub_add_cancel_left,abs_neg,abs_mul,abs_of_pos hu.1]
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact (scaled_limit hu.1).mul_const _

theorem finite_limit (hr : 0 < r) (c : ℝ) :
    Tendsto (fun β => ∫ v in (0:ℝ)..r, Z (scaled β) c v) (𝓝[>] (0:ℝ))
      (𝓝 (∫ v in (0:ℝ)..r, Z (fun x => 1/x) c v)) := by
  simp_rw [intervalIntegral.integral_of_le hr.le]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 2*|c|) ?_ ?_
    (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)) ?_
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (((scaledKernel hβ).cont_Z c).mono Ioc_subset_Ioi_self).aestronglyMeasurable
      measurableSet_Ioc
  · filter_upwards [self_mem_nhdsWithin] with β hβ
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs]
    exact (scaledKernel hβ).bound_Z hu.1 c
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  exact Z_limit hu.1 c

theorem flat_error (hr : 1 ≤ r) :
    |π^2/6 - (∫ v in (0:ℝ)..r, Z (fun x => 1/x) 2 v)| ≤ 2*bound r := by
  have hh : Tendsto (fun β => 2*riccatiLimit (2/β)) (𝓝[>] (0:ℝ)) (𝓝 (π^2/6)) := by
    have hu := (riccati_outer.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop
      (by norm_num : (0:ℝ) < 2))).const_mul 2
    simpa only [Function.comp_def,← div_eq_mul_inv,show 2*(π^2/12) = π^2/6 by ring] using hu
  refine le_of_tendsto ((hh.sub (finite_limit (zero_lt_one.trans_le hr) 2)).abs) ?_
  filter_upwards [self_mem_nhdsWithin] with β hβ
  obtain ⟨hi,he⟩ := Z_scaled hβ (by norm_num : (0:ℝ) < 2)
  have ht := intervalIntegral_tendsto_integral_Ioi 0 hi (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)
  rw [he] at ht
  refine le_of_tendsto ((ht.sub_const _).abs) ?_
  filter_upwards [eventually_ge_atTop r] with s hs
  exact (scaledKernel hβ).difference hr hs

theorem flat : Tendsto (fun R => ∫ v in (0:ℝ)..R, Z (fun x => 1/x) 2 v)
    atTop (𝓝 (π^2/6)) := by
  have ht : Tendsto (fun x : ℝ => log x/x) atTop (𝓝 0) := by
    apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_log_atTop).congr'
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply,pow_one,exp_neg,exp_log hx,div_eq_mul_inv]
  have hu := (((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_div_atTop 12).add
    (ht.const_mul 4)).const_mul 2
  rw [mul_zero,add_zero,mul_zero] at hu
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hu (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  rw [Real.dist_eq,abs_sub_comm]
  exact (flat_error hx).trans_eq (by unfold bound; simp only [id_eq]; ring)

end HawkingRadiation.ReferenceWave.Osc
