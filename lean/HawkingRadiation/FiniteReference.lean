import HawkingRadiation.FiniteSupport

/-! # Cancellation of the finite-temperature support shift

The explicit smooth family supplies the first-order mass correction.
Its contribution to the signed support cancels the horizon term.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Support

private theorem rate_div {f : ℝ → ℝ} {K : ℝ}
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), |f τ| ≤ K * τ^2) :
    Tendsto (fun τ => f τ / τ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hu := ht.const_mul K
  rw [mul_zero] at hu
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [h,self_mem_nhdsWithin] with τ hτ hp
  have hp' : 0 < τ := hp
  rw [Function.comp_apply,abs_div,abs_of_pos hp', div_le_iff₀ hp']
  linarith

theorem reference_shift {ρ : ℝ} (hρ : 6 ≤ ρ) :
    Tendsto (fun τ => (atCut (reference τ) ρ - cost seriesMoment muStar AStar +
      penalty * (τ/(2*AStar)))/τ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨_,_,hk⟩ := reference_rates hρ
  have ha := rate_div (f := fun τ => alpha (reference τ)-AStar) (hk.mono fun _ h => h.1)
  have hm := rate_div (f := fun τ => (reference τ).Mg ρ-muStar*(1-τ/(2*AStar)))
    (hk.mono fun _ h => h.2)
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hb : Tendsto (fun τ => alpha (reference τ)) (𝓝[>] (0:ℝ)) (𝓝 AStar) := by
    have hu := (ha.mul ht).add_const AStar
    rw [zero_mul,zero_add] at hu
    apply hu.congr'
    filter_upwards [self_mem_nhdsWithin] with τ hp
    rw [div_mul_cancel₀ _ (show 0 < τ from hp).ne',sub_add_cancel]
  have hx := (hm.const_mul seriesMoment).sub
    ((ha.div (hb.mul_const AStar) (mul_pos AStar_pos AStar_pos).ne').const_mul
      (12*π-2*seriesMoment))
  rw [mul_zero,zero_div,mul_zero,sub_zero] at hx
  apply hx.congr'
  filter_upwards [self_mem_nhdsWithin] with τ ht'
  have hu := alpha_pos (reference τ)
  have hv := AStar_pos
  have hp : 0 < τ := ht'
  simp only [Pi.div_apply]
  unfold atCut penalty cost
  field_simp
  ring

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ}

theorem cold_scale (ht : Tendsto t atTop (𝓝 0)) (hτ : ∀ n, (e n).τ = 4*π*t n) :
    Tendsto (fun n => (e n).τ) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => (e n).temperature.1⟩
  simp_rw [hτ]
  simpa only [mul_zero] using ht.const_mul (4*π)

theorem scale_pos (hτ : ∀ n, (e n).τ = 4*π*t n) (n : ℕ) : 0 < t n := by
  have hp := (e n).temperature.1
  rw [hτ] at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem reference_cancel (hρ : 6 ≤ ρ) (ht : Tendsto t atTop (𝓝 0))
    (hτ : ∀ n, (e n).τ = 4*π*t n)
    (hd : Tendsto (fun n => alpha (e n)) atTop (𝓝 AStar)) :
    Tendsto (fun n => (cost seriesMoment muStar AStar -
      atCut (reference (e n).τ) ρ - penalty * ((e n).τ/(2*alpha (e n))))/t n)
      atTop (𝓝 0) := by
  have hp := AStar_pos
  have ha := tendsto_const_nhds (x := 1) (f := (atTop : Filter ℕ)) |>.div
    (hd.const_mul 2) (by positivity)
  have hs := (reference_shift hρ).comp (cold_scale ht hτ)
  have hl := (((tendsto_const_nhds (x := 1/(2*AStar))).sub ha).const_mul penalty).sub hs
  rw [sub_self,mul_zero,sub_zero] at hl
  have hh := hl.const_mul (4*π)
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  have h := alpha_pos (e n)
  have ht' := scale_pos hτ n
  simp only [Function.comp_apply,hτ,Pi.div_apply]
  field_simp
  ring

end HawkingRadiation
