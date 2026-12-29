import HawkingRadiation.AngularGreenBudget
import HawkingRadiation.AngularBarrier

/-!
# Large angular order on a fixed compact shell

For every exterior the centrifugal coefficient has a strictly positive
minimum on [2,3]. Four alternating field and momentum increments give a
uniform fourth power of the angular eigenvalue below this shell barrier.
-/
noncomputable section
namespace HawkingRadiation.Angular.Green
open Set Filter

variable {e : Exterior} {Λ w α : ℝ} {X : Mode e Λ w}

lemma shell_minimum (e : Exterior) :
    ∃ α, 0 < α ∧ ∀ r ∈ Icc (2:ℝ) 3, 2*α ≤ centrifugal e r := by
  have hc : ContinuousOn (centrifugal e) (Icc 2 3) := by
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hr₀ := zero_lt_one.trans hr'
    exact (((e.dA hr').continuousAt.mul (e.dg hr').continuousAt).div
      (continuousAt_id.pow 2) (pow_pos hr₀ _).ne').continuousWithinAt
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr (by norm_num)) hc
  have hx' : 1 < x := by linarith [hx.1]
  have hp := div_pos (mul_pos (e.A_pos hx'.le) (e.speed_bounds hx').1)
    (pow_pos (zero_lt_one.trans hx') 2)
  refine ⟨centrifugal e x/2,half_pos hp,?_⟩
  intro r hr
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact hm hr

private structure Growth (X : Mode e Λ w) (α : ℝ) : Prop where
  positive : 0 < α
  eigen : 0 ≤ Λ
  start : X.u 2 = 0
  unit : X.q 2 = 1
  barrier : ∀ r ∈ Icc (2:ℝ) 3, α*Λ ≤ e.A r*Λ-w^2*r^2/e.g r

namespace Growth

variable (h : Growth X α)
include h

private lemma increasing : MonotoneOn X.q (Icc 2 3) ∧ MonotoneOn X.u (Icc 2 3) := by
  refine cooperative (by norm_num) (by rw [h.unit]; norm_num) h.start.ge ?_
  intro r hr
  have hr' : 1 < r := by linarith [hr.1]
  have hg := (e.speed_bounds hr').1
  exact ⟨_,1/(r^2*e.g r),(mul_nonneg h.positive.le h.eigen).trans (h.barrier r hr),
    by positivity,X.dq r hr',(X.du r hr').congr_deriv (by ring)⟩

private lemma field {s : ℝ} (hs : 2 ≤ s) (ht : s+1/10 ≤ 3) :
    X.q s/90 ≤ X.u (s+1/10) := by
  have hs' : s ∈ Icc (2:ℝ) 3 := ⟨hs,by linarith⟩
  have hq : 0 ≤ X.q s := by
    have he := h.increasing.1 (left_mem_Icc.mpr (by norm_num)) hs' hs
    linarith [h.unit]
  have hu := h.start.ge.trans (h.increasing.2 (left_mem_Icc.mpr (by norm_num)) hs' hs)
  have hm : MonotoneOn (fun r => X.u r-r*(X.q s/9)) (Icc s (s+1/10)) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have hr₀ : r ≤ 3 := hr.2.trans ht
    have hg := (e.speed_bounds hr').1
    have hg' := (e.speed_bounds hr').2.1.trans (e.f_lt_one hr'.le).le
    have hd : r^2*e.g r ≤ 9 := (mul_le_of_le_one_right (sq_nonneg r) hg').trans
      (by nlinarith)
    refine ⟨_,(X.du r hr').fun_sub ((hasDerivAt_id' r).mul_const (X.q s/9)),?_⟩
    rw [one_mul,sub_nonneg]
    exact (div_le_div_of_nonneg_left hq (by positivity) hd).trans
      (div_le_div_of_nonneg_right (h.increasing.1 hs' ⟨hs.trans hr.1,hr₀⟩ hr.1)
        (by positivity))
  have he := hm (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith)) (by linarith)
  linarith

private lemma step {s : ℝ} (hs : 2 ≤ s) (ht : s+1/5 ≤ 3) :
    α*Λ/900 * X.q s ≤ X.q (s+1/5) := by
  let t := s+1/10
  have ht' : t ∈ Icc (2:ℝ) 3 := ⟨by unfold t; linarith,by unfold t; linarith⟩
  have ht₀ := h.start.ge.trans (h.increasing.2 (left_mem_Icc.mpr (by norm_num)) ht' ht'.1)
  have hp := mul_nonneg h.positive.le h.eigen
  have hu : X.q s/90 ≤ X.u t := h.field hs ht'.2
  have hm : MonotoneOn (fun r => X.q r-r*(α*Λ*X.u t)) (Icc t (s+1/5)) := by
    apply Transfer.mono_of_deriv (convex_Icc _ _)
    intro r hr
    have hr' : r ∈ Icc (2:ℝ) 3 := ⟨ht'.1.trans hr.1,hr.2.trans ht⟩
    have hr₀ : 1 < r := by linarith [hr'.1]
    refine ⟨_,(X.dq r hr₀).fun_sub ((hasDerivAt_id' r).mul_const (α*Λ*X.u t)),?_⟩
    rw [one_mul,sub_nonneg]
    exact mul_le_mul (h.barrier r hr') (h.increasing.2 ht' hr' hr.1) ht₀
      (hp.trans (h.barrier r hr'))
  have hts : t ≤ s+1/5 := by unfold t; linarith
  have he := hm (left_mem_Icc.mpr hts) (right_mem_Icc.mpr hts) hts
  have hq := h.increasing.1 (left_mem_Icc.mpr (by norm_num)) ht' ht'.1
  have hh := mul_le_mul_of_nonneg_left hu hp
  unfold t at he hq hh
  linarith only [he,hq,hh,h.unit]

private lemma endpoint : (α/900)^4/90 * Λ^4 ≤ X.u 3 := by
  have hp : 0 ≤ α*Λ/900 := div_nonneg (mul_nonneg h.positive.le h.eigen) (by norm_num)
  have h₁ := h.step (s := 2) (by norm_num) (by norm_num)
  have h₂ := h.step (s := 2+1/5) (by norm_num) (by norm_num)
  have h₃ := h.step (s := 2+1/5+1/5) (by norm_num) (by norm_num)
  have h₄ := h.step (s := 2+1/5+1/5+1/5) (by norm_num) (by norm_num)
  have h₅ := h.field (s := 2+1/5+1/5+1/5+1/5) (by norm_num) (by norm_num)
  have hh := (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₁ hp).trans h₂) hp).trans h₃)
      hp).trans h₄
  rw [h.unit] at hh
  refine le_trans ?_ (h₅.trans (h.increasing.2 (by norm_num) (by norm_num) (by norm_num)))
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 90))

end Growth

theorem shell_growth (e : Exterior) :
    ∃ α β : ℝ, 0 < α ∧ 0 < β ∧ ∀ Λ w, 0 ≤ Λ → w^2 ≤ α*Λ →
      β*Λ^4 ≤ transfer e Λ w := by
  obtain ⟨α,hα,hc⟩ := shell_minimum e
  refine ⟨α,(α/900)^4/90,hα,by positivity,?_⟩
  intro Λ w hΛ hw
  obtain ⟨hu,hq⟩ := basis_start e Λ 0 1 w
  have hg : Growth (basis e Λ 0 1 w) α := by
    refine ⟨hα,hΛ,hu,hq,?_⟩
    intro r hr
    have hr' : 1 < r := by linarith [hr.1]
    have h₁ := (e.speed_bounds hr').1
    have h₂ := (e.speed_bounds hr').2.1.trans (e.f_lt_one hr'.le).le
    have he := mul_le_mul_of_nonneg_right (hc r hr) hΛ
    unfold centrifugal at he
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)] at he
    rw [le_sub_iff_add_le,← le_sub_iff_add_le',div_le_iff₀ h₁]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hα.le hΛ)
    have h₄ := mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hr'.le) (mul_nonneg hα.le hΛ)
    linarith only [h₃,h₄,he,mul_le_mul_of_nonneg_right hw (sq_nonneg r)]
  exact hg.endpoint.trans (le_abs_self _)

end HawkingRadiation.Angular.Green
