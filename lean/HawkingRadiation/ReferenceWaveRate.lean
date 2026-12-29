import HawkingRadiation.ReferenceWaveLogLimit
import HawkingRadiation.StabilityRate

/-! # Rate for the reference travel time

Apply the same stability estimate at two different temperatures. This
avoids differentiating the inverse radial chart through its degenerate
limit. The lapse, mass and integrated travel time converge fast enough
to freeze the logarithmic coefficient at the extremal geometry.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open HawkingRadiation.Stability

theorem log_power (n : ℕ) :
    Tendsto (fun τ : ℝ => τ*log (1/τ)^n) (𝓝[>] 0) (𝓝 0) := by
  apply ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp log_den).congr'
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  rw [Function.comp_apply,one_div,log_inv,neg_neg,exp_log (show 0 < τ from hτ),mul_comm]

def tol (τ : ℝ) := 1/log (1/τ)^2

theorem tol_small : Tendsto tol (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · unfold tol
    simpa only [one_div,Pi.inv_apply,inv_pow,zero_pow (by decide : 2 ≠ 0)] using!
      log_den.inv_tendsto_atTop.pow 2
  filter_upwards [log_den.eventually (eventually_gt_atTop 0)] with τ hτ
  exact show 0 < 1/log (1/τ)^2 by positivity

def Accurate (τ s : ℝ) :=
  Near (reference τ) 60 s ∧
    ∃ d, Profile (reference τ) (scale τ) (AStar/2) d (mass τ)

theorem accurate :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Accurate τ (tol τ) ∧ ∀ᶠ θ in 𝓝[>] (0:ℝ), Accurate θ (tol τ) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp := (log_power 16).const_mul 10000
  rw [mul_zero] at hp
  have hh := (reference_at_cut (le_refl 60)).and reference_eventually
  filter_upwards [tol_small.eventually eventually_small,hp.eventually_lt_const one_pos,
    hp.eventually_lt_const penalty_pos,log_den.eventually (eventually_gt_atTop 0),hh,
    self_mem_nhdsWithin] with τ hs h₁ h₂ hl hc hτ
  have hu (θ : ℝ) (hθ : θ ≤ τ)
      (hx : 1/2 ≤ (reference θ).A (1+θ) ∧
        atCut (reference θ) 60 - cost Support.seriesMoment muStar AStar ≤ θ)
      (he : (reference θ).τ = θ) : Near (reference θ) 60 (tol τ) := by
    apply near_of_cost hs le_rfl
    · rw [he]
      apply hθ.trans
      unfold tol
      field_simp
      linarith only [h₁]
    · rw [he]
      exact hx.1
    apply (hx.2.trans hθ).trans
    unfold tol
    field_simp
    linarith only [h₂]
  refine ⟨⟨hu τ le_rfl hc.1 hc.2.1,hc.2.2⟩,?_⟩
  filter_upwards [ht.eventually_lt_const (show 0 < τ from hτ),hh] with θ hθ hd
  exact ⟨hu θ hθ.le hd.1 hd.2.1,hd.2.2⟩

namespace Accurate
variable {τ θ s : ℝ} (h : Accurate τ s) (g : Accurate θ s)
include h g

theorem lapse_gap : |lapse τ-lapse θ| ≤ 6*s := by
  obtain ⟨_,he⟩ := h.2
  obtain ⟨_,hf⟩ := g.2
  rw [lapse,lapse,← (he.core 2 (by norm_num)).2,← (hf.core 2 (by norm_num)).2]
  exact (h.1.speed g.1 (by norm_num : (2:ℝ) ∈ Icc (101/100:ℝ) 60)).2.1

theorem mass_gap : |mass τ-mass θ| ≤ 624*s := by
  have hh := (h.1.speed g.1 (by norm_num : (6:ℝ) ∈ Icc (101/100:ℝ) 60)).1
  unfold mass Exterior.Mg
  rw [show 6*(1-(reference τ).g 6)-6*(1-(reference θ).g 6) =
    6*((reference θ).g 6-(reference τ).g 6) by ring,abs_mul,abs_sub_comm]
  norm_num
  linarith only [hh]

theorem speed_gap {r : ℝ} (hr : 2 ≤ r) : |(reference τ).g r-(reference θ).g r| ≤ 104*s := by
  rcases le_total r 6 with hlo|hhi
  · exact (h.1.speed g.1 ⟨by linarith,by linarith⟩).1
  obtain ⟨_,he⟩ := h.2
  obtain ⟨_,hf⟩ := g.2
  have hp : 0 < r := by linarith
  rw [he.speed_eq hhi,hf.speed_eq hhi,sub_sub_sub_cancel_left,← sub_div,
    abs_div,abs_of_pos hp,abs_sub_comm,div_le_iff₀ hp]
  exact (h.mass_gap g).trans (by nlinarith only [hhi,h.1.pos])

theorem lead_gap {r : ℝ} (hr : 2 ≤ r) :
    |lead (reference τ).g r - lead (reference θ).g r| ≤
      (104/(AStar/50)^2)*s := by
  obtain ⟨_,he⟩ := h.2
  obtain ⟨_,hf⟩ := g.2
  have hu := he.travel_bound hr
  have hv := hf.travel_bound hr
  have hA := AStar_pos
  have hs := h.1.pos
  have hc : 0 ≤ 104*s/(AStar/50) := by positivity
  rw [lead,lead,← integral_sub hu.1 hv.1,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hu.1.const_mul (104*s/(AStar/50))) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hg := hr.trans (le_of_lt hx)
    have hx' : 0 < x := by linarith
    have ha := he.middle_floor hg
    have hb := hf.middle_floor hg
    have hp : 0 < (reference τ).g x := lt_of_lt_of_le (by positivity) ha
    have hq : 0 < (reference θ).g x := lt_of_lt_of_le (by positivity) hb
    simp only [Real.norm_eq_abs,travel]
    rw [show 1/((reference τ).g x*x^2)-1/((reference θ).g x*x^2) =
      ((reference θ).g x-(reference τ).g x)/((reference θ).g x) *
        (1/((reference τ).g x*x^2)) by field_simp,
      abs_mul,abs_of_pos (by positivity : 0 < 1/((reference τ).g x*x^2)),abs_div,
      abs_of_pos hq,abs_sub_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div₀ (by positivity) (h.speed_gap g hg) (by linarith) (by linarith))
        (by positivity)
  rw [integral_const_mul]
  have hr' : 0 < r := by linarith
  apply (mul_le_mul_of_nonneg_left hu.2.2 hc).trans
  field_simp
  nlinarith only [hr,hs]

end Accurate

def limitSpeed (r : ℝ) := limUnder (𝓝[>] (0:ℝ)) (fun τ => (reference τ).g r)

theorem speed_limit {r : ℝ} (hr : 2 ≤ r) :
    Tendsto (fun τ => (reference τ).g r) (𝓝[>] (0:ℝ)) (𝓝 (limitSpeed r)) := by
  apply tendsto_nhds_limUnder
  apply cauchy_iff_exists_le_nhds.mp
  refine Metric.cauchy_iff.mpr ⟨inferInstance,?_⟩
  intro ε hε
  have ht := (tendsto_nhdsWithin_iff.mp tol_small).1.const_mul 104
  rw [mul_zero] at ht
  obtain ⟨τ,hτ,_,h⟩ := ((ht.eventually_lt_const hε).and accurate).exists
  refine ⟨_,image_mem_map (show {θ | Accurate θ (tol τ)} ∈ 𝓝[>] (0:ℝ) from h),?_⟩
  rintro _ ⟨θ,hθ,rfl⟩ _ ⟨φ,hφ,rfl⟩
  rw [Real.dist_eq]
  exact (Accurate.speed_gap hθ hφ hr).trans_lt hτ

end HawkingRadiation.ReferenceWave
