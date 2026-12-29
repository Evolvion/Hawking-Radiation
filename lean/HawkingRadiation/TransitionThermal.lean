import HawkingRadiation.TransitionTemperature
import HawkingRadiation.TransitionScaleBase

/-! # Dependence of the integrated wave response on temperature -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

open Transfer HawkingRadiation.Uniform

theorem envelope_cont (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ContinuousWithinAt (fun u => envelope (Charged.exterior u)) (Ioc (0:ℝ) 1) τ := by
  have ht := baseScale_cont hτ
  have hp := baseScale_pos τ
  exact (ht.tendsto.mul ((thermalBudget_cont hp).tendsto.comp ht.tendsto)).div ht.tendsto.sqrt
    (sqrt_pos.mpr hp).ne'

/-- The reflection coefficients are insensitive to the free phases at the two ends. -/
theorem charged_pairing_cont (hτ : τ ∈ Ioc (0:ℝ) 1) (hr : 1 < r)
    (hp : ∀ k, 0 < k → ContinuousWithinAt
      (fun u => (baseModes u).p k (baseScale u * r)) (Ioc (0:ℝ) 1) τ)
    (hq : ∀ k, 0 < k → ContinuousWithinAt
      (fun u => (baseModes u).q k (baseScale u * r)) (Ioc (0:ℝ) 1) τ) :
    ContinuousWithinAt (fun u => pairing (Charged.exterior u) (Charged.exterior u) r)
      (Ioc (0:ℝ) 1) τ := by
  let t := baseScale τ
  have ht : 0 < t := baseScale_pos _
  have hs := (baseScale_cont hτ).tendsto
  have hx (u : ℝ) : baseScale u < baseScale u*r := lt_mul_of_one_lt_right (baseScale_pos u) hr
  have hw : Tendsto (fun u => (baseModes u).mean (baseModes u) (baseScale u*r))
      (𝓝[Ioc (0:ℝ) 1] τ) (𝓝 ((baseModes τ).mean (baseModes τ) (baseScale τ*r))) := by
    unfold Modes.mean
    refine tendsto_integral_filter_of_dominated_convergence _
      (.of_forall fun u => (baseModes u).weighted_measurable (baseModes u) (hx u)) ?_
      ((weighted_integrable (half_pos ht)).div_const (√(t/2))) ?_
    · filter_upwards [hs.eventually_const_lt (half_lt_self ht)] with u hu
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using
        thermal_weight_bound (baseModes u) (half_pos ht) hk hu.le hr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hu := outer_lt ((baseModes τ).out hk) ht (hx τ)
    have hv := inner_lt ((baseModes τ).inc hk) ht (hx τ)
    exact (kernel_scale_limit ht hk hu hv hs (hp k hk).tendsto (hq k hk).tendsto).mul_const _
  exact hs.mul hw

theorem Direction.temp_cont_of_pairing (d : Direction) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hs : 1 < s) (hp : ∀ r, 1 < r → ContinuousWithinAt
      (fun u => pairing (Charged.exterior u) (Charged.exterior u) r) (Ioc (0:ℝ) 1) τ) :
    ContinuousWithinAt (fun u => d.price u s) (Ioc (0:ℝ) 1) τ := by
  let C (u : ℝ) := controlConstant s (s+1) u * envelope (Charged.exterior u)
  have hc : ContinuousWithinAt C (Ioc (0:ℝ) 1) τ :=
    (controlConstant_cont hs hτ _).continuousWithinAt.mul (envelope_cont hτ)
  unfold price
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun u => d.integrand_measurable u s) ?_
    ((decay_integrable zero_lt_one).const_mul (C τ+1)) ?_
  · filter_upwards [self_mem_nhdsWithin,hc.tendsto.eventually_lt_const (lt_add_one _)] with u hu h
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    refine (d.integrand_bound hs (lt_add_one _) hu ⟨le_rfl,(lt_add_one _).le⟩ hr).trans ?_
    exact mul_le_mul_of_nonneg_right h.le (decay_pos (zero_lt_one.trans hr)).le
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  exact ((d.optical_temp hτ hr s).continuousWithinAt.mul (hp r hr)).tendsto

end HawkingRadiation.Response
