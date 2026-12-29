import HawkingRadiation.TraceComparison
import HawkingRadiation.TransitionRow
import HawkingRadiation.FreedomWall

/-! # Low-frequency control of logarithmic loss in horizon units -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

variable {e : Exterior} {k w b : ℝ}

/-- In horizon units the frequency is w = ω r_h = k T_H r_h. -/
def loss (e : Exterior) (w : ℝ) := -log (probability₀ e (w / horizonScale e))

theorem loss_nonneg (e : Exterior) (hw : 0 < w) : 0 ≤ loss e w := by
  have hh := probability₀_mem e (div_pos hw (horizonScale_pos e))
  exact neg_nonneg.mpr (log_nonpos hh.1.le hh.2)

theorem loss_integrable (e : Exterior) : IntegrableOn (loss e) (Ioi 0) := by
  have ht := horizonScale_pos e
  have h := integrableOn_Ioi_comp_mul_left_iff (loss e) 0 ht
  simp only [loss,mul_div_cancel_left₀ _ ht.ne',mul_zero] at h
  exact h.mp (exterior_log_budget e).1

theorem loss_integral (e : Exterior) :
    (∫ w in Ioi 0, loss e w) = horizonScale e * logarithmicLoss e := by
  have ht := horizonScale_pos e
  have h := integral_comp_mul_left_Ioi' (loss e) 0 ht
  simp only [loss,mul_div_cancel_left₀ _ ht.ne',mul_zero,smul_eq_mul] at h
  exact h.symm

theorem probability_lower (e : Exterior) (hk : 0 < k) (hw : horizonScale e * k < 1) :
    (horizonScale e*k/100)^2 ≤ probability₀ e k := by
  have ht := horizonScale_pos e
  have hs := thermal_speed e ht
  have hr := (lt_div_iff₀ hk).mpr hw
  obtain ⟨P,Q,ho,hi,_⟩ := exteriorSpectrum_physical e k hk
  have hh := (Freedom.inv_bounds ho hi ht hk hr).2
  have hu := Response.row_small hs ho hk hr (by rw [mul_one_div, div_self hk.ne'])
  rw [Freedom.totalRow,Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at hh
  have hx : (P.D Q (1/k))⁻¹ ≤ 40000 := by
    have hy := pow_le_pow_left₀ (by positivity) hu 2
    have hz := pow_le_pow_left₀ (mul_pos ht hk).le hw.le 2
    nlinarith only [hy,hz,hh,mul_nonneg (norm_nonneg (P.F (1/k))) (norm_nonneg (P.B (1/k)))]
  have hp := (probability₀_mem e hk).1
  rw [probability₀,unscale,(exteriorSpectrum_physical e).eq_wave hs ht hk ho hi hr] at hp ⊢
  have hd := pos_of_mul_pos_right hp (by positivity)
  have he := (inv_le_comm₀ hd (by norm_num : (0:ℝ) < 40000)).mp hx
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*horizonScale e^2*k^2))
  exact le_of_eq (by ring)

theorem low_point (e : Exterior) (hw : 0 < w) (hb : w < 1) :
    loss e w ≤ 2*(log 100-log w) := by
  have ht := horizonScale_pos e
  have hh := probability_lower e (div_pos hw ht)
    (by rwa [mul_div_cancel₀ _ ht.ne'])
  rw [mul_div_cancel₀ _ ht.ne'] at hh
  refine (neg_le_neg (log_le_log (by positivity) hh)).trans_eq ?_
  rw [log_pow,log_div hw.ne' (by norm_num)]
  push_cast
  ring

theorem low_integral (e : Exterior) (hb : 0 < b) (hu : b < 1) :
    (∫ w in Ioc 0 b, loss e w) ≤ 2*b*(1+log (100/b)) := by
  have hi : IntervalIntegrable (fun w : ℝ => 2*(log 100-log w)) volume 0 b :=
    (intervalIntegrable_const.sub intervalIntegral.intervalIntegrable_log').const_mul 2
  refine (setIntegral_mono_on ((loss_integrable e).mono_set Ioc_subset_Ioi_self)
    hi.1 measurableSet_Ioc
    (fun _ hw => low_point e hw.1 (hw.2.trans_lt hu))).trans_eq ?_
  rw [← intervalIntegral.integral_of_le hb.le,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const intervalIntegral.intervalIntegrable_log',
    intervalIntegral.integral_const,smul_eq_mul,integral_log_from_zero,
    log_div (by norm_num) hb.ne']
  ring

end HawkingRadiation.Uniform.Trace
