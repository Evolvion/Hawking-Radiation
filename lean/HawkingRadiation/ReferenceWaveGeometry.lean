import HawkingRadiation.ReferenceWaveExpansion

/-! # Limiting geometry entering the real-space coefficient

The speed is a uniform limit on the entire closed exterior of the
matching sphere. In particular the shift and the finite middle
response can both be calculated from this same metric.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

theorem speed_bound :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ r, 2 ≤ r → |(reference τ).g r-limitSpeed r| ≤ 104*tol τ := by
  filter_upwards [accurate] with τ hτ r hr
  exact le_of_tendsto ((speed_limit hr).const_sub ((reference τ).g r)).abs
    (hτ.2.mono fun _ hθ => hτ.1.speed_gap hθ hr)

theorem speed_uniform :
    TendstoUniformlyOn (fun τ => (reference τ).g) limitSpeed (𝓝[>] (0:ℝ)) (Ici 2) := by
  have hh := (tendsto_nhdsWithin_iff.mp tol_small).1.const_mul 104
  rw [mul_zero] at hh
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [speed_bound,hh.eventually_lt_const hε] with τ hτ hu r hr
  rw [dist_comm,Real.dist_eq]
  exact (hτ r hr).trans_lt hu

theorem speed_continuous : ContinuousOn limitSpeed (Ici 2) := by
  apply speed_uniform.continuousOn
  apply Eventually.frequently
  filter_upwards with τ r hr
  exact ((reference τ).dg (lt_of_lt_of_le (by norm_num : (1:ℝ)<2) hr)).continuousAt.continuousWithinAt

theorem speed_floor {r : ℝ} (hr : 2 ≤ r) : AStar/50 ≤ limitSpeed r := by
  apply ge_of_tendsto (speed_limit hr)
  filter_upwards [reference_eventually] with τ hτ
  obtain ⟨_,_,h⟩ := hτ
  linarith only [h.middle_floor hr]

theorem speed_tail {r : ℝ} (hr : 6 ≤ r) : limitSpeed r = 1-muStar/r := by
  apply tendsto_nhds_unique (speed_limit (by linarith : 2 ≤ r))
  apply ((frozen_mass.tends.div_const r).const_sub 1).congr'
  filter_upwards [reference_eventually] with τ hτ
  obtain ⟨_,_,h⟩ := hτ
  exact (h.speed_eq hr).symm

theorem travel_integrable {r : ℝ} (hr : 2 ≤ r) :
    IntegrableOn (travel limitSpeed) (Ioi r) := by
  have hp := AStar_pos
  exact (travel_control (by linarith : 0 < r) (by positivity : 0 < AStar/50)
    (speed_continuous.mono (Ioi_subset_Ici_iff.mpr hr))
    (fun _ hx => speed_floor (hr.trans hx.le))).1

theorem shift_eq : bStar = lead limitSpeed 2 - 1/AStar := by
  rw [bStar,tendsto_nhds_unique lead_limit (travel_limit le_rfl)]

theorem middle_eq {r : ℝ} (hr : r ∈ Icc (2:ℝ) 12) :
    Inner.middle limitSpeed r = lead limitSpeed r := by
  rw [Inner.middle,← intervalIntegral.integral_Ioi_sub_Ioi (travel_integrable hr.1) hr.2,
    lead,lead,add_sub_cancel]

end HawkingRadiation.ReferenceWave
