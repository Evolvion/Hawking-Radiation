import HawkingRadiation.StabilityFinite
import HawkingRadiation.GeometricRate
import HawkingRadiation.DensityCoreFixed

/-! # Suppressing the logarithm in the fixed-interval comparison

Both exteriors obey the same finite inequality. We use a tolerance
s = 1 / log(e/t)². Every fixed power of the logarithm is absorbed
by one positive power of temperature.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Support Density Stability

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ} {P : Exterior → ℝ}

def CutRate (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    atCut (e n) ρ - atCut (reference (e n).τ) ρ ≤ K*t n*scaleLog (t n)

theorem CoreLimit.cut_rate (c : CoreLimit e t) (hc : Competitor P e) (hw : Coarse e t P ρ) :
    CutRate e t ρ := by
  obtain ⟨K,hK,hh⟩ := hw
  refine ⟨K,hK,?_⟩
  filter_upwards [hh] with n hn
  apply le_of_mul_le_mul_left _ (scale_pos c.scale n)
  linarith only [hn,hc.cheaper n]

theorem reference_at_cut (hρ : 60 ≤ ρ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), 1/2 ≤ (reference τ).A (1+τ) ∧
      atCut (reference τ) ρ - cost seriesMoment muStar AStar ≤ τ := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨K,_,hk⟩ := reference_rates (ρ := ρ) (by linarith)
  have he := (ht.pow 2).const_mul K
  norm_num at he
  filter_upwards [Layer.parameter_spec lStar_mem, hk,he.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/4),ht.eventually_lt_const one_pos,
    self_mem_nhdsWithin,(reference_shift (ρ := ρ) (by linarith)).eventually_lt_const zero_lt_one]
    with τ hp hn ha hb hτ hh
  have hτ' : 0 < τ := hτ
  constructor
  · have hl : (reference τ).A (1+τ) = (reference τ).A (101/100) := by
      rw [reference,Function.comp_apply,Layer.family_eq lStar_mem hp.1]
      exact (Layer.core_region lStar_mem hp.1 (r := 1+τ) (by linarith)
        (by change τ < 1 at hb; linarith)).2.1.trans
          (Layer.core_region lStar_mem hp.1 (r := 101/100) (by norm_num) (by norm_num)).2.1.symm
    rw [hl]
    have hu : 974/1000 ≤ AStar := (core_bounds lStar_mem).1
    linarith only [hu,(abs_le.mp hn.1).1,ha]
  have h₁ := penalty_pos
  have h₂ := AStar_pos
  rw [div_lt_iff₀ hτ'] at hh
  linarith only [hh,show 0 ≤ penalty*(τ/(2*AStar)) by positivity]

namespace CoreLimit
variable (c : CoreLimit e t)
include c

theorem log_cost (K : ℝ) {y : ℝ} (hy : 0 < y) :
    ∀ᶠ n in atTop, K*t n*scaleLog (t n) ≤ y*((1/scaleLog (t n)^2)^8/10000) := by
  have hh := (c.log_small 17).const_mul (10000*K)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually_lt_const hy,c.log_one] with n hn hl
  have hp := zero_lt_one.trans_le hl
  field_simp
  linarith only [hn]

theorem log_scale : Tendsto (fun n => 1/scaleLog (t n)^2) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [one_div,Pi.inv_apply,inv_pow,zero_pow (by decide : 2 ≠ 0)] using ((c.log_large.inv_tendsto_atTop).pow 2 :
      Tendsto (fun n => (scaleLog (t n))⁻¹ ^ 2) atTop (𝓝 (0^2)))
  filter_upwards [c.log_one] with n hn
  have hp := zero_lt_one.trans_le hn
  exact show 0 < 1/scaleLog (t n)^2 by positivity

theorem calibrated (hρ : 60 ≤ ρ) (hr : CutRate e t ρ) :
    ∀ᶠ n in atTop, Near (e n) ρ (1/scaleLog (t n)^2) ∧
      Near (reference (e n).τ) ρ (1/scaleLog (t n)^2) := by
  obtain ⟨K,hK,hco⟩ := hr
  have ht := cold_scale c.cold c.scale
  have hu : 1/2 < AStar := by unfold AStar; linarith [(core_bounds lStar_mem).1]
  filter_upwards [ht.eventually (reference_at_cut hρ),ht.eventually reference_temperature,
    c.log_scale.eventually eventually_small,c.moving.eventually_const_lt hu,
    c.log_cost (4*π) zero_lt_one,c.log_cost (4*π+K) penalty_pos,
    hco,c.log_one] with n hh hτ hs ha hl hc hk ho
  have hp := scale_pos c.scale n
  have h₁ : 4*π*t n ≤ 4*π*t n*scaleLog (t n) := le_mul_of_one_le_right (by positivity) ho
  have h₂ : (e n).τ ≤ (1/scaleLog (t n)^2)^8/10000 := by
    rw [c.scale]
    linarith only [h₁,hl]
  have h₃ : (e n).τ + K*t n*scaleLog (t n) ≤ penalty*((1/scaleLog (t n)^2)^8/10000) := by
    rw [c.scale]
    linarith only [hc,h₁]
  constructor
  · apply near_of_cost hs hρ h₂
    · have h₄ : 1+t n ≤ 1+(e n).τ := by rw [c.scale]; nlinarith [pi_gt_three]
      exact ha.le.trans ((e n).lapse_mono (show 1 ≤ 1+t n by linarith)
        (show 1 ≤ 1+(e n).τ by linarith) h₄)
    linarith only [h₃,hh.2,hk]
  apply near_of_cost hs hρ (by rw [hτ]; exact h₂) (by rw [hτ]; exact hh.1)
  have h₄ : 0 ≤ K*t n*scaleLog (t n) :=
    mul_nonneg (mul_nonneg hK hp.le) (zero_le_one.trans ho)
  linarith only [h₃,hh.2,h₄]

theorem fixed_interval (hρ : 60 ≤ ρ) (hr : CutRate e t ρ) :
    Density.Fixed e t ρ := by
  refine ⟨fun n => 104*(1/scaleLog (t n)^2),?_,?_⟩
  · have hh := c.log_large.inv_tendsto_atTop.const_mul 104
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [c.log_one] with n hn
    have hu := zero_lt_one.trans_le hn
    rw [Pi.inv_apply]
    field_simp
  filter_upwards [c.calibrated hρ hr] with n hn x hx
  exact (hn.1.speed hn.2 hx).1

end CoreLimit
end HawkingRadiation
