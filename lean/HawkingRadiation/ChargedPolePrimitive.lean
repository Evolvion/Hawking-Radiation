import HawkingRadiation.ChargedPoleBound
import HawkingRadiation.ReferenceWaveOuterCosine

/-! # The primitive of the charged pole term -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged.Pole
open ReferenceWave

open ReferenceWave.Outer

def plain (z : ℝ) :=
  (1-cos (2*z))/(8*z^4) + sin (2*z)/(12*z^3) +
    (cos (2*z)-6)/(12*z^2) - sin (2*z)/(6*z)

def primitive (z : ℝ) := plain z - 2*B z/3

variable {z : ℝ}

set_option maxHeartbeats 600000 in
theorem deriv (hz : 0 < z) :
    HasDerivAt primitive (pole 1 z-1/3/z) z := by
  have hd := hasDerivAt_id' z
  have hh := hd.const_mul 2
  have h₁ := (hh.cos.const_sub 1).fun_div ((hd.fun_pow 4).const_mul 8) (by positivity)
  have h₂ := hh.sin.fun_div ((hd.fun_pow 3).const_mul 12) (by positivity)
  have h₃ := (hh.cos.sub_const 6).fun_div ((hd.fun_pow 2).const_mul 12) (by positivity)
  have h₄ := hh.sin.fun_div (hd.const_mul 6) (by positivity)
  refine (((((h₁.fun_add h₂).fun_add h₃).fun_sub h₄).fun_sub
    (((dB hz).const_mul 2).div_const 3))).congr_deriv ?_
  simp only [pole,one_mul,sinc_of_ne_zero hz.ne',cos_two_mul']
  field_simp
  ring_nf
  rw [sin_sq]
  ring

private theorem toZero : Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds

private theorem small {f : ℝ → ℝ} {a L : ℝ}
    (h : ∀ z, 0 < z → |f z-a| ≤ L*z) :
    Tendsto f (𝓝[>] 0) (𝓝 a) := by
  have hh := toZero.const_mul L
  rw [mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  rw [Real.dist_eq]
  exact h z hz

theorem origin : Tendsto primitive (𝓝[>] 0) (𝓝 (-(25/36))) := by
  have hs : Tendsto (fun z : ℝ => (1-sinc z^2)/z^2) (𝓝[>] 0) (𝓝 (1/3)) := by
    apply small (L:=3)
    intro z hz
    rw [show (1-sinc z^2)/z^2-1/3=(1-sinc z^2-z^2/3)/z^2 by field_simp,
      abs_div,abs_of_pos (sq_pos_of_pos hz),div_le_iff₀ (sq_pos_of_pos hz)]
    exact (sinc_local hz).2.trans_eq (by ring)
  have hd : Tendsto (fun z : ℝ => (1-sinc (2*z))/z^2) (𝓝[>] 0) (𝓝 (2/3)) := by
    apply small (L:=16)
    intro z hz
    rw [show (1-sinc (2*z))/z^2-2/3 = -(sinc (2*z)-1+(2*z)^2/6)/z^2 by field_simp; ring,
      abs_div,abs_neg,abs_of_pos (sq_pos_of_pos hz),div_le_iff₀ (sq_pos_of_pos hz)]
    exact (sinc_error (by positivity : 0 < 2*z)).trans_eq (by ring)
  have hb : Tendsto B (𝓝[>] 0) (𝓝 0) := by
    apply small (L:=1)
    intro z hz
    rw [sub_zero,one_mul]
    exact B_bound hz.le
  have h₁ := continuous_sinc.continuousAt.tendsto.comp toZero
  have h₂ := continuous_sinc.continuousAt.tendsto.comp (toZero.const_mul 2)
  have hh := ((((hs.neg.div_const 4).sub (hd.div_const 6)).sub
    ((h₁.pow 2).div_const 6)).sub (h₂.div_const 3)).sub ((hb.const_mul 2).div_const 3)
  norm_num at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  simp only [primitive,plain,sinc_of_ne_zero hp.ne',sinc_of_ne_zero (show 2*x ≠ 0 by positivity),
    cos_two_mul']
  field_simp
  ring_nf
  rw [sin_sq]
  ring

private theorem vanish {f : ℝ → ℝ} (h : ∀ x, |f x| ≤ 1) :
    Tendsto (fun z => f z/z) atTop (𝓝 0) := by
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr ?_
  have hh : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hh
  filter_upwards [eventually_gt_atTop 0] with x hx
  rw [Function.comp_apply,abs_div,abs_of_pos hx]
  exact div_le_div_of_nonneg_right (h x) hx.le

theorem plain_limit : Tendsto plain atTop (𝓝 0) := by
  have hc := vanish (fun z => abs_cos_le_one (2*z))
  have hs := vanish (fun z => abs_sin_le_one (2*z))
  have hi : Tendsto (fun z : ℝ => 1/z) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hh := (((((hi.sub hc).mul (hi.pow 3)).div_const 8).add
    ((hs.mul (hi.pow 2)).div_const 12)).add
      (((hc.sub (hi.const_mul 6)).mul hi).div_const 12)).sub (hs.div_const 6)
  norm_num at hh
  refine hh.congr' (.of_forall fun z => ?_)
  unfold plain
  ring

theorem infty : Tendsto (fun z => primitive z+1/3*log z) atTop
    (𝓝 (-(eulerMascheroniConstant+log 2)/3)) := by
  have hh := plain_limit.sub (B_limit.div_const 3)
  rw [zero_sub,← neg_div] at hh
  refine hh.congr' (.of_forall fun z => ?_)
  unfold primitive cosinePart
  ring

variable {k x : ℝ}

theorem scaled_deriv (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (fun y => k^2*primitive (k*y)) (pole k x-k^2/3/x) x := by
  refine (((deriv (mul_pos hk hx)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul
    (k^2)).congr_deriv ?_
  simp only [pole,one_mul]
  field_simp

theorem far_deriv (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (fun y => k^2*(primitive (k*y)+1/3*log (k*y))) (pole k x) x := by
  have hd := (hasDerivAt_id' x).const_mul k
  refine ((((deriv (mul_pos hk hx)).comp x hd).fun_add
    ((hd.log (mul_pos hk hx).ne').const_mul (1/3))).const_mul (k^2)).congr_deriv ?_
  simp only [pole,one_mul]
  field_simp
  ring

end HawkingRadiation.Charged.Pole
