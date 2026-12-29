import HawkingRadiation.TraceGain
import HawkingRadiation.TraceHigh

/-! # How much of the gain must lie in a fixed physical band? -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

variable {e : Exterior} {a b C : ℝ}

theorem high_integral (hb : 0 < b)
    (hu : ∀ k > 0, -log (probability₀ e k) ≤ C/(horizonScale e*k)^2) :
    (∫ w in Ioi b, loss e w) ≤ C / b := by
  have ht := horizonScale_pos e
  have hs : (-2 : ℝ) < -1 := by norm_num
  have hi := integrableOn_Ioi_rpow_of_lt hs hb
  refine (setIntegral_mono_on ((loss_integrable e).mono_set (Ioi_subset_Ioi hb.le))
    (hi.const_mul C) measurableSet_Ioi ?_).trans_eq ?_
  · intro w hw
    have hp := hb.trans (mem_Ioi.mp hw)
    have hh := hu _ (div_pos hp ht)
    rw [mul_div_cancel₀ _ ht.ne'] at hh
    rw [Real.rpow_neg hp.le,Real.rpow_two,← div_eq_mul_inv]
    exact hh
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hs hb,show (-2:ℝ)+1 = -1 by norm_num,
    Real.rpow_neg_one]
  ring

theorem window (he : e.regularOutside) (ha : 0 < a) (hu : a < 1) (hab : a ≤ b)
    (hc : ∀ k > 0, -log (probability₀ (Charged.exterior e.τ) k) ≤
      C/(horizonScale (Charged.exterior e.τ)*k)^2) :
    π/2 * geometricDeficit e - 2*a*(1+log (100/a)) - C/b ≤
      ∫ w in Ioc a b, gain e w := by
  have hb := ha.trans_le hab
  have hi (f : Exterior) : IntegrableOn (loss f) (Ioc a b) :=
    (loss_integrable f).mono_set (fun _ hw => ha.trans hw.1)
  have hl : 0 ≤ ∫ w in Ioc 0 a, loss e w := setIntegral_nonneg measurableSet_Ioc
    (fun _ hw => loss_nonneg _ hw.1)
  have hh : 0 ≤ ∫ w in Ioi b, loss e w := setIntegral_nonneg measurableSet_Ioi
    (fun _ hw => loss_nonneg _ (hb.trans hw))
  rw [← gain_integral he]
  unfold gain
  rw [integral_sub (loss_integrable _) (loss_integrable _),
    integral_sub (hi _) (hi _),split_loss _ ha.le hab,split_loss e ha.le hab]
  linarith only [hl,hh,low_integral (Charged.exterior e.τ) ha hu,high_integral hb hc]

theorem uniform_window (he : e.regularOutside) (ha : 0 < a) (hu : a < 1) (hab : a ≤ b) :
    π/2 * geometricDeficit e - 2*a*(1+log (100/a)) - (9/25)/b ≤
      ∫ w in Ioc a b, gain e w :=
  window he ha hu hab (fun _ hk => quadratic_log_bound hk)

end HawkingRadiation.Uniform.Trace
