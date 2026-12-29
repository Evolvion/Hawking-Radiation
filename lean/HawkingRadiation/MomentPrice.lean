import HawkingRadiation.InnerSeries
import HawkingRadiation.MomentFinite

/-! # A common finite estimate along sequences -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Moment
open Density HawkingRadiation.Inner

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {ρ π₀ B a η : ℝ} {p : Prop}

theorem retain_along (c : CoreLimit e t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (ha : 0 < a) (hf : ∀ᶠ n in atTop, Floor ρ a (e n)) (hB : 0 ≤ B)
    (hs : ∀ᶠ n in atTop, Core (e n) (t n) (startSeq ρ π₀ e t n) (paths ρ π₀ e t n) ∧
      Inner.budget (startSeq ρ π₀ e t n) (speed (e n) (t n) (paths ρ π₀ e t n)) ≤ B*t n)
    (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      price*t n*momentSeq e t ρ π₀ n + leading (e n) (t n) ≤
        inner ρ π₀ (t n) (e n) + K*(t n)^2*scaleLog (t n) + η*t n*excessPos (e n) ρ := by
  let A := AStar/2
  let L := 1+(|π₀|+ρ/a)
  let m := 1/(2*L)
  let M := upper A a
  have hA := half_pos AStar_pos
  have hL : 1 ≤ L := le_add_of_nonneg_right
    (by have hpos : 0 < ρ := by linarith
        positivity)
  have hl := zero_lt_one.trans_le hL
  have hm : 0 < m := by unfold m; positivity
  have hM : 2 ≤ M := upper_large hA ha
  have hM' : 0 < M := by linarith
  have hg := factor_pos hA hM' hm
  let z := η/factor A M m
  have hz : 0 < z := div_pos hη hg
  refine ⟨cost A M m L B z,(cost_pos hA hM' hm hl hB hz).le,?_⟩
  have ht := cold_scale c.cold c.scale
  have hr := (alpha_reference.comp ht).div c.fixed AStar_pos.ne'
  rw [div_self AStar_pos.ne'] at hr
  filter_upwards [hs,hf,c.cold.eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    c.fixed.eventually_const_lt (half_lt_self AStar_pos),
    c.moving.eventually_const_lt (half_lt_self AStar_pos),
    (alpha_reference.comp ht).eventually_const_lt (half_lt_self AStar_pos),
    ht.eventually reference_temperature,ht.eventually rn_reference,
    hr.eventually_lt_const (by norm_num : (1:ℝ) < 2)] with n hn hf' ht' h₁ h₂ h₃ h₄ h₅ h₆
  have hp := scale_pos c.scale n
  have hR := mixedRadius_core (h₄.trans (c.scale n)) hn.1.start
  have hu : startSeq ρ π₀ e t n ≤ L*t n := (start_cap (π₀:=π₀) hp ha hρ hf').trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp.le)
  have hv := anchor hR h₅ hA h₃.le hL (start_ge (e n) hp hρ hπ) hu
  have hy := initial hn.1 hA h₁.le ha (hf' _ (left_mem_Icc.mpr (by linarith)))
  have he := retain hn.1 hv hρ ht'.le h₂.le h₁.le hM hy hB hn.2 hz h₆.le
  have hq : factor A M m*z = η := mul_div_cancel₀ _ hg.ne'
  change _ ≤ _ + _ + factor A M m*z*t n*excessPos (e n) ρ at he
  rw [hq] at he
  exact he.trans (add_le_add_left (add_le_add_left
    (le_add_of_nonneg_right (radial_nonneg _ _ _)) _) _)

theorem reference_along (c : CoreLimit e t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (ha : 0 < a) (hf : ∀ᶠ n in atTop, Floor ρ a (refs e n)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
      momentSeq (refs e) t ρ π₀ n ≤ K*t n*scaleLog (t n) ∧
      |inner ρ π₀ (t n) (refs e n)-leading (refs e n) (t n)| ≤
        K*(t n)^2*scaleLog (t n) := by
  let A := AStar/2
  let L := 1+(|π₀|+ρ/a)
  let m := 1/(2*L)
  have hA := half_pos AStar_pos
  have hρ' : 0 < ρ := by linarith
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hl := zero_lt_one.trans_le hL
  have hm : 0 < m := by unfold m; positivity
  have hC := firstCost_pos hA hm hl
  have hD := tailFactor_pos hA hm
  have hK := kernelBound_pos
  let R := 2*kernelBound*L^2*ρ^4
  let K := 3*tailFactor A m+firstCost A m L+R
  have hR : 0 < R := by unfold R; positivity
  have ht := cold_scale c.cold c.scale
  have hu : ∀ᶠ n in atTop, (refs e n).τ = 4*π*t n := by
    filter_upwards [ht.eventually reference_temperature] with n hn using hn.trans (c.scale n)
  refine ⟨K,by unfold K; positivity,?_⟩
  filter_upwards [path_limit (f:=refs e) c hρ hπ hu ha hf,hf,c.log_one,
    (alpha_reference.comp ht).eventually_const_lt (half_lt_self AStar_pos),
    ht.eventually rn_reference] with n hn h₁ h₂ h₃ h₄
  have hp := scale_pos c.scale n
  have hv : startSeq ρ π₀ (refs e) t n ≤ L*t n := (start_cap (π₀:=π₀) hp ha hρ h₁).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hp.le)
  have g := anchor hn h₄ hA h₃.le hL (start_ge (refs e n) hp hρ hπ) hv
  have h₅ := zero_le_one.trans h₂
  constructor
  · have hh : 3*tailFactor A m ≤ K := by unfold K; linarith only [hR,hC]
    exact g.bound_linear.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh hp.le) h₅)
  have h₆ := radial_upper (p:=harmonic ρ π₀ (refs e n)) hp hρ
    (B:=L) (fun _ hx => (harmonic_bound π₀ ha h₁ hx).trans (le_add_of_nonneg_left zero_le_one))
  have h₇ := radial_nonneg ρ (t n) (harmonic ρ π₀ (refs e n))
  rw [Density.inner,full,add_sub_right_comm]
  apply (abs_add_le ..).trans
  rw [abs_of_nonneg h₇]
  have h₈ := mul_le_mul_of_nonneg_right (show firstCost A m L+R ≤ K by
    unfold K; linarith only [hD]) (mul_nonneg (sq_nonneg (t n)) h₅)
  have h₉ := le_mul_of_one_le_right (mul_nonneg hR.le (sq_nonneg (t n))) h₂
  refine (add_le_add g.bound_power h₆).trans ?_
  unfold R at h₈ h₉
  linarith only [h₈,h₉]

end HawkingRadiation.Moment
