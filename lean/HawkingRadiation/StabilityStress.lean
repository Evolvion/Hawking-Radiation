import HawkingRadiation.StabilityResidual
import HawkingRadiation.StabilityOuter
import HawkingRadiation.StabilityTransport

/-! # Stress residual and the physical pressure at a moving cut -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability

open Support

variable [Calibration] {e : Exterior} {a ρ t r w x y b : ℝ}

namespace SmallDefect
variable (h : SmallDefect e a ρ t)
include h

theorem outside :
    (∀ r ∈ Icc (6:ℝ) ρ, |e.M r-e.Mg ρ| + |e.A r-1| + |e.W r| ≤ outerConstant ρ*t^6) ∧
    (∫ r in Icc (6:ℝ) ρ, e.V r) ≤ outerConstant ρ*t^6 :=
  exterior_estimate frameL_mem h.large h.mass (pow_pos h.pos 6).le h.gap_six
    h.outer_lengths (h.floor h.left)

theorem initial : 0 ≤ e.T a := by
  apply mul_nonneg (e.A_pos h.start.le).le
  have hw : 0 ≤ e.W a := mul_nonneg (sq_nonneg _) h.pressure.le
  exact sub_nonneg.mpr (le_trans (min_le_right _ _) (max_eq_right hw).le)

theorem terminal : e.T 6 ≤ outerConstant ρ*t^6 := by
  have hu := h.outside.1 6 ⟨le_rfl,by linarith [h.large]⟩
  have hb : e.T 6 ≤ |e.W 6| :=
    (mul_le_mul_of_nonneg_left ((sub_le_self _ (e.Z_nonneg 6)).trans (le_abs_self _))
      (e.A_pos (by norm_num : (1:ℝ) ≤ 6)).le).trans
      (mul_le_of_le_one_left (abs_nonneg _) (e.lapse_le_one (by norm_num)))
  linarith only [hu,hb,abs_nonneg (e.M 6-e.Mg ρ),abs_nonneg (e.A 6-1)]

theorem residual (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ 6) :
    (∫ r in Icc x y, e.V r) ≤ e.T y-e.T x+1000000*t^6 := by
  have hu := e.pressure_residual frameL_mem (h.start.trans_le hx) hxy hy (h.floor hx)
  have hl : scoreAt e y ≤ log (e.Mg ρ) :=
    h.score_bound ⟨hx.trans hxy,by linarith [h.large]⟩ (feasible e y)
  have hs : e.F frameL y-e.F frameL x ≤ t^6 := by
    change scoreAt e y-scoreAt e x ≤ t^6
    linarith only [h.middle ⟨hx,hxy.trans hy⟩,hl,h.gap]
  linarith only [hu,hs]

theorem clipped (hr : r ∈ Icc a 6) :
    |e.W r-e.Z r| ≤ 2*(outerConstant ρ+1000000)*t^6 := by
  have hi (x y : ℝ) (hx : a ≤ x) : 0 ≤ ∫ s in Icc x y, e.V s :=
    setIntegral_nonneg measurableSet_Icc (fun _ hs => e.V_nonneg
      ((h.start.le.trans hx).trans hs.1))
  have hl := h.residual le_rfl hr.1 hr.2
  have hu := h.residual hr.1 hr.2 le_rfl
  have hp := mul_pos (outerConstant_pos h.large) (pow_pos h.pos 6)
  have hb : |e.T r| ≤ (outerConstant ρ+1000000)*t^6 := by
    rw [abs_le]
    constructor <;> linarith only [hl,hu,h.initial,h.terminal,hp,hi a r le_rfl,hi r 6 hr.1]
  rw [Exterior.T,abs_mul,abs_of_pos (e.A_pos (h.start.le.trans hr.1))] at hb
  linarith only [hb,mul_le_mul_of_nonneg_right (h.floor hr.1) (abs_nonneg (e.W r-e.Z r))]

theorem residual_total :
    (∫ r in Icc a ρ, e.V r) ≤ (2*outerConstant ρ+1000000)*t^6 := by
  have hg : 6 ≤ ρ := by linarith [h.large]
  have h₁ := h.residual le_rfl h.left le_rfl
  have hi₁ := e.residual_integrable h.start h.left
  have hi₂ := e.residual_integrable (by norm_num : (1:ℝ) < 6) hg
  have he : (∫ r in Icc a ρ, e.V r) =
      (∫ r in Icc a 6, e.V r) + (∫ r in Icc 6 ρ, e.V r) := by
    rw [integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (h.left.trans hg),
      ← intervalIntegral.integral_of_le h.left,← intervalIntegral.integral_of_le hg,
      intervalIntegral.integral_add_adjacent_intervals
        ((intervalIntegrable_iff_integrableOn_Icc_of_le h.left).mpr hi₁)
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hg).mpr hi₂)]
  linarith only [he,h₁,h.initial,h.terminal,h.outside.2]

theorem residual_log :
    (∫ r in Icc a ρ, e.V r/r) ≤ (2*outerConstant ρ+1000000)*t^6 := by
  have hv := e.residual_integrable h.start (h.left.trans (by linarith [h.large] : 6 ≤ ρ))
  have hu : ContinuousOn (fun r : ℝ => r⁻¹) (Icc a ρ) :=
    continuousOn_id.inv₀ (fun _ hr => (zero_lt_one.trans (h.start.trans_le hr.1)).ne')
  have hi := IntegrableOn.continuousOn_mul hu hv isCompact_Icc
  have hs : IntegrableOn (fun r => e.V r/r) (Icc a ρ) := by
    simpa only [div_eq_inv_mul] using hi
  refine le_trans (setIntegral_mono_on hs hv measurableSet_Icc ?_) h.residual_total
  intro r hr
  have hx := h.start.le.trans hr.1
  exact div_le_self (e.V_nonneg hx) hx

end SmallDefect
end HawkingRadiation.Stability
