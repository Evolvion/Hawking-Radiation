import HawkingRadiation.ReferenceWaveOuterStart
import HawkingRadiation.ReferenceWaveOuterCosine
import HawkingRadiation.ReferenceWaveQuadratic

/-! # Evaluation of the finite part at infinity -/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

private theorem mul_bounded {f g : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) {M : ℝ}
    (hg : ∀ z, |g z| ≤ M) :
    Tendsto (fun z => g z*f z) atTop (𝓝 0) := by
  have hh := hf.abs.const_mul M
  rw [abs_zero,mul_zero] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards with z
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hg z) (abs_nonneg _)

theorem phasePart_infty : Tendsto phasePart atTop (𝓝 0) := by
  have ha : Tendsto (fun z => A z/z) atTop (𝓝 0) := A_limit.div_atTop tendsto_id
  have hb := B_sublinear
  have hu : Tendsto (fun z => U z/z) atTop (𝓝 0) := by
    have hh := (mul_bounded ha (g := fun z => sin z^2) (M := 1) (fun z => by
      rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_sin_le_one _))).sub
        (mul_bounded hb (g := fun z => sin z*cos z) (M := 1) (fun z => by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (abs_cos_le_one _)))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards with z
    unfold U; ring
  have hv : Tendsto (fun z => V z/z) atTop (𝓝 0) := by
    have hh := (mul_bounded ha (fun z => abs_sin_le_one (2*z))).sub
      (mul_bounded hb (fun z => abs_cos_le_one (2*z)))
    rw [sub_zero] at hh
    apply hh.congr'
    filter_upwards with z
    unfold V; ring
  have hc : Tendsto (fun z => C z/z) atTop (𝓝 0) := by
    have hh := (mul_bounded ha (fun z => abs_cos_le_one (2*z))).add
      (mul_bounded hb (fun z => abs_sin_le_one (2*z)))
    rw [add_zero] at hh
    apply hh.congr'
    filter_upwards with z
    unfold C; ring
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have he := (((hu.mul (hi.pow 2)).const_mul (-4)).sub
    ((hv.mul hi).const_mul 2)).sub (hc.const_mul 4)
  norm_num at he
  apply he.congr'
  filter_upwards with z
  unfold phasePart
  ring

theorem freePart_infty : Tendsto freePart atTop (𝓝 0) := by
  have hi := tendsto_inv_atTop_zero (𝕜 := ℝ)
  have h₁ := mul_bounded hi abs_sin_le_one
  have h₂ := mul_bounded hi abs_cos_le_one
  have h₃ := mul_bounded hi (fun z => abs_sin_le_one (2*z))
  have h₄ := mul_bounded hi (fun z => abs_cos_le_one (2*z))
  have hh := (((((h₁.pow 2).mul (hi.pow 2)).div_const (-4)).sub
    (((h₁.mul h₂).mul hi).const_mul (7/6))).sub
      (((h₄.div_const 12).sub (hi.const_mul (3/2))).mul hi)).sub (h₃.const_mul (11/6))
  norm_num at hh
  apply hh.congr'
  filter_upwards with z
  unfold freePart
  ring

theorem primitive_infty (hz : Tendsto (fun R => ∫ v in (0:ℝ)..R, Zflat v)
    atTop (𝓝 (π^2/6))) :
    Tendsto (fun z => primitive z+11/3*log z) atTop
      (𝓝 (-11/3*(eulerMascheroniConstant+log 2)-2*π^2/3)) := by
  have hh := ((((phasePart_infty.add freePart_infty).sub ((A_limit.pow 2).const_mul 16)).sub
    (B_limit.const_mul (11/3))).add (hz.const_mul 2))
  convert hh using 1
  · funext z
    unfold primitive smoothPart cosinePart
    ring
  congr 1
  ring

variable {k : ℝ}

theorem near_exact (m : ℝ) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, density1 m k x-drift k m/x) = m*k^2*(primitive k+419/36) := by
  let f (x : ℝ) := density1 m k x-drift k m/x
  have hi := near_integrable m hk
  have hc : ContinuousOn (fun a => ∫ x in (1:ℝ)..a, f x) (Icc 0 1) := by
    have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := 1) (b := 0) (f := f) (by
        rw [uIcc_comm,uIcc_of_le zero_le_one]
        exact (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi))
    rwa [uIcc_comm,uIcc_of_le zero_le_one] at hh
  have ht := ((hc 0 (left_mem_Icc.mpr zero_le_one)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGT zero_lt_one)).tendsto.neg
  have hs : Tendsto (fun z : ℝ => k*z) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul k
      rwa [mul_zero] at hh
    filter_upwards [self_mem_nhdsWithin] with z hz using mul_pos hk hz
  have hl := (((primitive_zero.comp hs).const_mul (m*k^2)).const_sub (m*k^2*primitive k))
  have he := tendsto_nhds_unique ht (hl.congr' (f₂ := fun a => -(∫ x in (1:ℝ)..a, f x)) (by
    filter_upwards [self_mem_nhdsWithin,eventually_nhdsWithin_of_eventually_nhds
      (eventually_lt_nhds zero_lt_one)] with z hz hz'
    have hp : 0 < z := hz
    have hj : IntervalIntegrable f volume z 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.le]
      exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hi).mono_set
        (Ioc_subset_Ioc_left hp.le)
    rw [← intervalIntegral.integral_symm,intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x => m*k^2*primitive (k*x)) (f' := f) (by
        rw [uIcc_of_le hz'.le]
        exact fun _ hx => primitive_delta hk (hp.trans_le hx.1)) hj,
      mul_one,Function.comp_apply]))
  rw [← intervalIntegral.integral_symm] at he
  unfold f at he
  rw [he]
  ring

theorem far_exact (hz : Tendsto (fun R => ∫ v in (0:ℝ)..R, Zflat v)
    atTop (𝓝 (π^2/6))) (m : ℝ) (hk : 0 < k) :
    (∫ x in Ioi 1, density1 m k x) = m*k^2*(-11/3*(eulerMascheroniConstant+log 2)-
      2*π^2/3 - (primitive k+11/3*log k)) := by
  let p (x : ℝ) := m*k^2*(primitive (k*x)+11/3*log (k*x))
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt p (density1 m k x) x := by
    have hu := (hasDerivAt_id' x).const_mul k
    have hp := mul_pos hk hx
    apply ((((dPrimitive hp).comp x hu).fun_add ((hu.log hp.ne').const_mul (11/3))).const_mul
      (m*k^2)).congr_deriv
    rw [density1_eq m hk hx]
    field_simp
    ring
  have hi := tail_integrable m hk
  have hh := (((primitive_infty hz).comp (tendsto_id.const_mul_atTop hk)).sub_const
    (primitive k+11/3*log k)).const_mul (m*k^2)
  apply tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi 1 hi tendsto_id)
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with z hz'
  rw [id,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := p) (f' := density1 m k) (by
      rw [uIcc_of_le hz'.le]
      exact fun _ hx => hd _ (zero_lt_one.trans_le hx.1))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hz'.le).mpr
      (hi.mono_set Ioc_subset_Ioi_self))]
  simp only [p,Function.comp_apply,id,mul_one,mul_sub]

theorem fixed_coefficient_of_flat (hz : Tendsto (fun R => ∫ v in (0:ℝ)..R, Zflat v)
    atTop (𝓝 (π^2/6))) (m : ℝ) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, density1 m k x-drift k m/x) +
      (∫ x in Ioi 1, density1 m k x) =
        m*k^2*(419/36-11/3*(eulerMascheroniConstant+log (2*k))-2*π^2/3) := by
  rw [near_exact m hk,far_exact hz m hk,log_mul (by norm_num) hk.ne']
  ring

/-- Nonstatic finite wall correction at any positive frequency. -/
theorem fixed_coefficient (m : ℝ) (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, density1 m k x-drift k m/x) +
      (∫ x in Ioi 1, density1 m k x) =
        m*k^2*(419/36-11/3*(eulerMascheroniConstant+log (2*k))-2*π^2/3) :=
  fixed_coefficient_of_flat Osc.flat m hk

end HawkingRadiation.ReferenceWave.Outer
