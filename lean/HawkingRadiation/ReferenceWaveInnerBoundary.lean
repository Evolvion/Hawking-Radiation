import HawkingRadiation.ReferenceWaveInnerRegular

/-! # Boundary values for the inner second variation -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Inner
open Throat HawkingRadiation.Finite

variable {k s : ℝ}

theorem ratio_pos (hk : 0 < k) : 0 < scaleRatio k := by unfold scaleRatio; positivity

theorem U_formula (k s : ℝ) :
    U k s = (∫ v in (0:ℝ)..(4*π*s), sin (scaleRatio k*v)/(exp v-1))/2 := by
  let f (v : ℝ) := sin (scaleRatio k*v)/(exp v-1)
  have he (v : ℝ) : L v*sin (2*k*v)/2 = (4*π/2)*f (4*π*v) := by
    unfold f L Osc.scaled Osc.unit
    rw [show scaleRatio k*(4*π*v) = 2*k*v by unfold scaleRatio; field_simp; ring]
    ring
  unfold U Osc.A
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by positivity : 4*π ≠ 0),mul_zero,smul_eq_mul]
  unfold f
  field_simp

theorem V_formula (k s : ℝ) :
    V k s = (∫ v in (0:ℝ)..(4*π*s), (1-cos (scaleRatio k*v))/(exp v-1))/2 := by
  let f (v : ℝ) := (1-cos (scaleRatio k*v))/(exp v-1)
  have he (v : ℝ) : L v*(1-cos (2*k*v))/2 = (4*π/2)*f (4*π*v) := by
    unfold f L Osc.scaled Osc.unit
    rw [show scaleRatio k*(4*π*v) = 2*k*v by unfold scaleRatio; field_simp; ring]
    ring
  unfold V Osc.B
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by positivity : 4*π ≠ 0),mul_zero,smul_eq_mul]
  unfold f
  field_simp

theorem U_top (hk : 0 < k) :
    Tendsto (U k) atTop (𝓝 (sineFactor (scaleRatio k)/2)) := by
  have hh := intervalIntegral_tendsto_integral_Ioi 0 (sine_integrable (scaleRatio k))
    (tendsto_id.const_mul_atTop (by positivity : 0 < 4*π))
  rw [sine_transform (ratio_pos hk)] at hh
  exact (hh.div_const 2).congr' (.of_forall fun s => (U_formula k s).symm)

theorem V_top (k : ℝ) : Tendsto (V k) atTop (𝓝 (cosineSeries (scaleRatio k)/2)) := by
  have hh := intervalIntegral_tendsto_integral_Ioi 0 (cosine_integrable (scaleRatio k))
    (tendsto_id.const_mul_atTop (by positivity : 0 < 4*π))
  rw [cosine_transform] at hh
  exact (hh.div_const 2).congr' (.of_forall fun s => (V_formula k s).symm)

theorem X_top (k : ℝ) : Tendsto (X k) atTop (𝓝 0) := by
  have hh := (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).const_div_atTop 1
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx
  have hu := kernel.bound x hx
  rw [Real.norm_eq_abs,X,abs_mul,abs_of_nonneg hu.1]
  exact (mul_le_of_le_one_right hu.1 (abs_sin_le_one _)).trans hu.2

def endpoint (A k : ℝ) := -16*k^2/A^2*sineFactor (scaleRatio k)^2 -
  6*k*(4*π)/A^2*sineFactor (scaleRatio k)

theorem primitive_top (A b : ℝ) (hk : 0 < k) :
    Tendsto (primitive A b k) atTop (𝓝 (endpoint A k)) := by
  have hx := X_top k
  have hu := U_top hk
  have hc : Tendsto (fun s => X k s*cos (k*s)) atTop (𝓝 0) :=
    hx.zero_mul_isBoundedUnder_le ⟨1,eventually_map.mpr (.of_forall fun s => by simpa using abs_cos_le_one (k*s))⟩
  have hs : Tendsto (fun s => X k s*sin (k*s)) atTop (𝓝 0) :=
    hx.zero_mul_isBoundedUnder_le ⟨1,eventually_map.mpr (.of_forall fun s => by simpa using abs_sin_le_one (k*s))⟩
  have hd : Tendsto (fun s => X k s*driven k s) atTop (𝓝 0) := by
    have hh := (hs.mul hu).sub (hc.mul (V_top k))
    rw [zero_mul,zero_mul,sub_zero] at hh
    apply hh.congr'
    filter_upwards with s
    unfold driven
    ring
  have h₁ := ((hx.pow 2).const_mul (-6/A^2)).sub (hc.const_mul (12*k/A^2+8*k*b/A))
  have h₂ := (h₁.add (hd.const_mul (32*k/A^2))).sub ((hu.pow 2).const_mul (64*k^2/A^2))
  convert h₂.sub (hu.const_mul (12*k*(4*π)/A^2)) using 2
  · rfl
  unfold endpoint
  ring

theorem X_zero (k : ℝ) : Tendsto (X k) (𝓝[>] (0:ℝ)) (𝓝 k) := by
  have hd := (((hasDerivAt_id' (0:ℝ)).const_mul k).sin).tendsto_slope_zero_right
  norm_num at hd
  have hf : Tendsto factor (𝓝[>] (0:ℝ)) (𝓝 1) := by
    have hu := (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
      nhdsWithin_le_nhds).const_mul (4*π)
    rw [mul_zero] at hu
    rw [tendsto_iff_dist_tendsto_zero]
    refine tendsto_const_nhds.squeeze' hu (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [Real.dist_eq]
    exact (factor_mem hx).2.2
  have hh := hf.mul hd
  rw [one_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← factor_eq,X]
  field_simp [(show 0 < x from hx).ne']

theorem U_zero (k : ℝ) : Tendsto (U k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hu := (show Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) from
    nhdsWithin_le_nhds).const_mul (|2*k|/2)
  rw [mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [Real.norm_eq_abs]
  exact kernel.small_A hx _

def initial (A b k : ℝ) := -18*k^2/A^2-8*k^2*b/A

theorem primitive_zero (A b : ℝ) (hk : 0 < k) :
    Tendsto (primitive A b k) (𝓝[>] (0:ℝ)) (𝓝 (initial A b k)) := by
  have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hx := X_zero k
  have hu := U_zero k
  have hc := continuous_cos.continuousAt.tendsto.comp (ht.const_mul k)
  rw [mul_zero,cos_zero] at hc
  have hd : Tendsto (driven k) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have hh := ht.const_mul (2*k)
    rw [mul_zero] at hh
    refine squeeze_zero_norm' ?_ hh
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Real.norm_eq_abs]
    exact driven_bound hk hs
  have h₁ := ((hx.pow 2).const_mul (-6/A^2)).sub ((hx.mul hc).const_mul (12*k/A^2+8*k*b/A))
  have h₂ := (h₁.add ((hx.mul hd).const_mul (32*k/A^2))).sub ((hu.pow 2).const_mul (64*k^2/A^2))
  convert h₂.sub (hu.const_mul (12*k*(4*π)/A^2)) using 2
  · rfl
  unfold initial
  ring

end HawkingRadiation.ReferenceWave.Inner
