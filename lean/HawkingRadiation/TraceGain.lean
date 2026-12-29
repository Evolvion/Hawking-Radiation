import HawkingRadiation.TraceLow
import HawkingRadiation.TraceLuminosity

/-! # Total logarithmic gain at fixed horizon area and temperature -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

variable {e : Exterior} {w : ℝ}

/-- Log of the transmission ratio at a common horizon frequency. -/
def gain (e : Exterior) (w : ℝ) :=
  loss (Charged.exterior e.τ) w - loss e w

theorem gain_eq (e : Exterior) (hw : 0 < w) :
    gain e w = log (probability₀ e (w/horizonScale e) /
      probability₀ (Charged.exterior e.τ) (w/horizonScale e)) := by
  have hs : horizonScale (Charged.exterior e.τ) = horizonScale e := by
    rw [horizonScale,horizonScale,Charged.temperature e.temperature]
  have hk := div_pos hw (horizonScale_pos e)
  rw [gain,loss,loss,hs,log_div (probability₀_mem _ hk).1.ne' (probability₀_mem _ hk).1.ne']
  ring

theorem gain_integrable (e : Exterior) : IntegrableOn (gain e) (Ioi 0) :=
  (loss_integrable _).sub (loss_integrable _)

theorem gain_integral (he : e.regularOutside) :
    (∫ w in Ioi 0, gain e w) = π/2 * geometricDeficit e := by
  have ht := e.temperature.1
  unfold gain
  rw [integral_sub (loss_integrable _) (loss_integrable _),loss_integral,loss_integral,
    charged_logarithmic e.temperature,logarithmic_identity he,horizonScale,
    Charged.temperature e.temperature,horizonScale,geometricDeficit]
  field_simp
  ring

theorem split_loss (e : Exterior) {a b : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) :
    (∫ w in Ioi 0, loss e w) =
    (∫ w in Ioc 0 a, loss e w) + (∫ w in Ioc a b, loss e w) +
      (∫ w in Ioi b, loss e w) := by
  have hi := loss_integrable e
  have hia := hi.mono_set (Ioi_subset_Ioi ha)
  rw [← Ioc_union_Ioi_eq_Ioi ha,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) hia,← Ioc_union_Ioi_eq_Ioi hb,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hia.mono_set Ioc_subset_Ioi_self) (hia.mono_set (Ioi_subset_Ioi hb)),add_assoc]
theorem low_numeric :
    2*0.0001*(1+log (100/0.0001)) < (0.00298:ℝ) := by
  have hh : log ((100:ℝ)/0.0001) < 13.9 := by
    have hl := pow_lt_pow_left₀ (show (2.718:ℝ) < exp 1 by linarith [exp_one_gt_d9])
      (by norm_num) (by decide : 139 ≠ 0)
    rw [← exp_nat_mul] at hl
    have hx : ((100:ℝ)/0.0001)^10 < exp (↑(139:ℕ)*1) := lt_trans (by norm_num) hl
    have hy := (log_lt_iff_lt_exp (by norm_num : (0:ℝ) < (100/0.0001)^10)).mpr hx
    rw [log_pow] at hy
    push_cast at hy
    linarith
  linarith

end HawkingRadiation.Uniform.Trace
