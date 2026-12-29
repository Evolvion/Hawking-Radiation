import HawkingRadiation.ReferenceWaveOuterBounds

/-! # Evaluation of the finite part at zero -/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

private theorem toZero : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

private theorem linear_limit {f : ℝ → ℝ} {a L : ℝ}
    (h : ∀ z, 0 < z → |f z-a| ≤ L*z) :
    Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have hh := toZero.const_mul L
  rw [mul_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Real.norm_eq_abs]
  exact h z hz

private theorem A_near : Tendsto (fun z => A z/z) (𝓝[>] 0) (𝓝 1) := by
  apply linear_limit (L := 2)
  intro z hz
  rw [show A z/z-1=(A z-z)/z by field_simp,abs_div,abs_of_pos hz,div_le_iff₀ hz]
  exact (A_start hz.le).trans_eq (by ring)

private theorem B_near : Tendsto (fun z => B z/z^2) (𝓝[>] 0) (𝓝 (1/2)) := by
  apply linear_limit (L := 2)
  intro z hz
  rw [show B z/z^2-1/2=(B z-z^2/2)/z^2 by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < z^2),div_le_iff₀ (by positivity)]
  exact (B_start hz.le).trans_eq (by ring)

private theorem sinc_near : Tendsto (fun z : ℝ => sinc z) (𝓝[>] 0) (𝓝 1) := by
  have hh := continuous_sinc.continuousAt.tendsto.comp toZero
  rw [sinc_zero] at hh
  exact hh

private theorem V_near : Tendsto (fun z => V z/z^2) (𝓝[>] 0) (𝓝 (3/2)) := by
  have ht := toZero.const_mul 2
  rw [mul_zero] at ht
  have hc := continuous_cos.continuousAt.tendsto.comp ht
  have hs := continuous_sinc.continuousAt.tendsto.comp ht
  rw [cos_zero] at hc
  rw [sinc_zero] at hs
  have hh := ((hs.const_mul 2).mul A_near).sub (hc.mul B_near)
  norm_num at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp : 0 < z := hz
  simp only [V,sinc_of_ne_zero (show 2*z ≠ 0 by positivity)]
  field_simp

private theorem C_near : Tendsto (fun z => C z/z) (𝓝[>] 0) (𝓝 1) := by
  have ht := toZero.const_mul 2
  rw [mul_zero] at ht
  have hc := continuous_cos.continuousAt.tendsto.comp ht
  have hs := continuous_sin.continuousAt.tendsto.comp ht
  rw [cos_zero] at hc
  rw [sin_zero] at hs
  have hh := (hc.mul A_near).add ((hs.mul B_near).mul toZero)
  norm_num at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp : 0 < z := hz
  simp only [C]
  field_simp

theorem phasePart_zero : Tendsto phasePart (𝓝[>] 0) (𝓝 (-9)) := by
  have hu : Tendsto (fun z => U z/z^3) (𝓝[>] 0) (𝓝 (1/2)) :=
    linear_limit (L := 7) (fun _ hz => U_start hz)
  have hh := ((hu.const_mul (-4)).sub (V_near.const_mul 2)).sub (C_near.const_mul 4)
  norm_num at hh
  apply hh.congr'
  filter_upwards with z
  unfold phasePart
  ring

private theorem square_limit :
    Tendsto (fun z : ℝ => (1-sinc z^2)/z^2) (𝓝[>] 0) (𝓝 (1/3)) := by
  apply linear_limit (L := 3)
  intro z hz
  rw [show (1-sinc z^2)/z^2-1/3 = (1-sinc z^2-z^2/3)/z^2 by field_simp,
    abs_div,abs_of_pos (by positivity : 0 < z^2),div_le_iff₀ (by positivity)]
  exact (sinc_local hz).2.trans_eq (by ring)

private theorem double_limit :
    Tendsto (fun z : ℝ => (1-sinc (2*z))/z^2) (𝓝[>] 0) (𝓝 (2/3)) := by
  apply linear_limit (L := 16)
  intro z hz
  rw [show (1-sinc (2*z))/z^2-2/3 = -(sinc (2*z)-1+(2*z)^2/6)/z^2 by field_simp; ring,
    abs_div,abs_neg,abs_of_pos (by positivity : 0 < z^2),div_le_iff₀ (by positivity)]
  exact (sinc_error (by positivity : 0 < 2*z)).trans_eq (by ring)

theorem freePart_zero : Tendsto freePart (𝓝[>] 0) (𝓝 (-(95/36))) := by
  have ht := toZero.const_mul 2
  rw [mul_zero] at ht
  have hs := continuous_sinc.continuousAt.tendsto.comp ht
  rw [sinc_zero] at hs
  have hh := (((square_limit.div_const 4).add (double_limit.const_mul (7/6))).add
    ((sinc_near.pow 2).div_const 6)).sub (hs.const_mul (11/3))
  norm_num at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp : 0 < z := hz
  simp only [freePart,sinc_of_ne_zero hp.ne',sinc_of_ne_zero (show 2*z ≠ 0 by positivity),
    sin_two_mul,cos_two_mul']
  field_simp
  ring_nf
  rw [sin_sq]
  ring

theorem primitive_zero : Tendsto primitive (𝓝[>] 0) (𝓝 (-(419/36))) := by
  have hz : Tendsto (fun z => ∫ v in (0:ℝ)..z, Zflat v) (𝓝[>] 0) (𝓝 0) := by
    have hh := toZero.const_mul 8
    rw [mul_zero] at hh
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [self_mem_nhdsWithin] with z hz
    have hp : 0 < z := hz
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 8) ?_).trans_eq
    · rw [sub_zero,abs_of_pos hp]
    rw [uIoc_of_le hp.le]
    intro x hx
    rw [Real.norm_eq_abs]
    exact Zflat_bound hx.1
  have ha := A_near.mul toZero
  have hb := B_near.mul (toZero.pow 2)
  have hh := ((((phasePart_zero.add freePart_zero).sub ((ha.pow 2).const_mul 16)).sub
    (hb.const_mul (22/3))).add (hz.const_mul 2))
  norm_num at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hp : 0 < z := hz
  rw [div_mul_cancel₀ _ hp.ne',div_mul_cancel₀ _ (show z^2 ≠ 0 by positivity)]
  rfl

end HawkingRadiation.ReferenceWave.Outer
