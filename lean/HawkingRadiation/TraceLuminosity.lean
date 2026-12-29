import HawkingRadiation.TraceMargin
import HawkingRadiation.TraceTradeoff
import HawkingRadiation.WarmBudget

/-! # A high-temperature lower bound with a geometric remainder -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform
open Transfer

/-- The nonnegative deficit in the integrated optical speed. -/
def geometricDeficit (e : Exterior) :=
  (2+e.τ)/6 - ∫ r in Ioi 1, e.g r/r^2

theorem geometricDeficit_nonneg (e : Exterior) : 0 ≤ geometricDeficit e :=
  sub_nonneg.mpr (integrated_speed e)

theorem geometricDeficit_eq_zero (e : Exterior) :
    geometricDeficit e = 0 ↔ ∀ r ≥ 1, e.A r = 1 ∧ e.f r = (1-1/r)*(1-(1-e.τ)/r) := by
  rw [geometricDeficit,sub_eq_zero,eq_comm,integrated_speed_eq_fields]

theorem trace_tangent (e : Exterior) {y : ℝ} (hy : 5 ≤ y) :
    60/(π^2*e.τ^2)*(exp (-y)*(y*(y^2/2 + 1.638 - logarithmicLoss e) + y + 1)) ≤
      sphericalPower e := by
  have hp := (exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e)
  have hm : Measurable (probability₀ e) := by
    have := exteriorSpectrum_measurable e
    unfold probability₀ unscale
    fun_prop
  have ht := e.temperature.1
  have he : luminosity (scalar e.τ (probability₀ e)) = sphericalPower e := by
    unfold sphericalPower luminosity Spectrum.total
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k hk
    have hk' : 0 < k := hk
    dsimp only [scalar,probability₀,unscale,horizonScale]
    rw [mul_pow,mul_assoc (4:ℝ) ((e.τ/(4*π))^2),mul_div_cancel_left₀ _ (by positivity)]
  rw [← he,luminosity_scalar ht]
  exact mul_le_mul_of_nonneg_left (tangent_integral hm hp (exterior_log_budget e).1
    le_rfl hy (Trace.planck_gain hy).le) (by positivity)

theorem high_margin (e : Exterior) (hτ : 0.65 ≤ e.τ) : 1.13 < sphericalPower e := by
  have ht := e.temperature.1
  refine (Trace.margin ⟨hτ,e.temperature.2⟩).trans_le (le_trans ?_
    (trace_tangent e (by norm_num : (5:ℝ) ≤ 5.2)))
  have hb : logarithmicLoss e ≤ π^2*(2+e.τ)/(3*e.τ) := warm_log_budget e
  gcongr

/-- All estimates other than the exact trace identity hold even without
smoothness. The identity gives an additional term whenever the metric differs from Reissner–Nordström. -/
theorem high_with_deficit {e : Exterior} (he : e.regularOutside) (hτ : 0.65 ≤ e.τ) :
    1.13 + 3.44/e.τ^3 * geometricDeficit e < sphericalPower e := by
  have ht := e.temperature.1
  have hl := trace_tangent e (by norm_num : (5:ℝ) ≤ 5.2)
  have hh : 3.44/e.τ^3 ≤ (120*5.2*exp (-5.2))/e.τ^3 := by
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith only [Trace.exp_bound]
  refine lt_of_lt_of_le ((add_lt_add_of_lt_of_le (Trace.margin ⟨hτ,e.temperature.2⟩)
    (mul_le_mul_of_nonneg_right hh (geometricDeficit_nonneg e))).trans_eq ?_) hl
  rw [logarithmic_identity he,geometricDeficit]
  field_simp
  ring

end HawkingRadiation.Uniform
