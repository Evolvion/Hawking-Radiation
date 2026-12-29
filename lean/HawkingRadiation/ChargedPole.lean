import HawkingRadiation.ChargedPolePrimitive

/-! # The finite charged pole integral -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Charged
open ReferenceWave

theorem pole_value {k : ℝ} (hk : 0 < k) :
    (∫ x in (0:ℝ)..1, pole k x-k^2/3/x) + (∫ x in Ioi 1, pole k x) =
      k^2*(25/36-(eulerMascheroniConstant+log (2*k))/3) := by
  have hs : Tendsto (fun z : ℝ => k*z) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hh := (show Tendsto (fun z : ℝ => z) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul k
      rwa [mul_zero] at hh
    filter_upwards [self_mem_nhdsWithin] with z hz using mul_pos hk hz
  have hn := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
    (f:=fun y => k^2*Pole.primitive (k*y)) zero_lt_one
    (fun _ hx => Pole.scaled_deriv hk hx.1) (pole_near hk)
    ((Pole.origin.comp hs).const_mul (k^2))
    (Pole.scaled_deriv hk zero_lt_one).continuousAt.continuousWithinAt.tendsto
  have hf := integral_Ioi_of_hasDerivAt_of_tendsto'
    (f:=fun y => k^2*(Pole.primitive (k*y)+1/3*log (k*y)))
    (fun x hx => Pole.far_deriv hk (zero_lt_one.trans_le hx)) (pole_far hk)
    ((Pole.infty.comp (tendsto_id.const_mul_atTop hk)).const_mul (k^2))
  rw [hn,hf,mul_one,log_mul (by norm_num) hk.ne']
  ring

end HawkingRadiation.Charged
