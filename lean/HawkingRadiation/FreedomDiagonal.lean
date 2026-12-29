import HawkingRadiation.FreedomEscape
import HawkingRadiation.FreedomCore
import HawkingRadiation.FreedomPower

/-! # Simultaneous limits at the horizon and infinity -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

structure Attains (e : ℕ → Exterior) (m : ℕ → ℝ) (a d : ℝ) : Prop where
  smooth : ∀ n, Layer.Smooth (e n)
  mass : ∀ n, Tendsto (e n).M atTop (𝓝 (m n))
  cold : Cold e
  power : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar)
  lapse : Tendsto (fun n => (e n).A 1) atTop (𝓝 a)
  density : Tendsto (fun n => (e n).E 1) atTop (𝓝 d)

variable {a d : ℝ} {e E : ℕ → Exterior} {α m : ℕ → ℝ}

theorem stable_power (hc : Cold e)
    (hp : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar))
    (hα : Tendsto α atTop (𝓝 1)) (hτ : ∀ n, (E n).τ = α n*(e n).τ)
    (hd : ∀ n, |Angular.power (E n) - Angular.power (e n)| ≤ (e n).τ^2) :
    Tendsto (slope E (Angular.power ∘ E)) atTop (𝓝 sigmaStar) := by
  have hh : Tendsto (fun n => (Angular.power (E n)-Angular.power (e n))/(e n).τ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hc
    filter_upwards with n
    have hn := (e n).temperature.1
    rw [Real.norm_eq_abs,abs_div,abs_of_pos hn,div_le_iff₀ hn,← sq]
    exact hd n
  have hi := (hp.add hh).div hα one_ne_zero
  rw [add_zero,div_one] at hi
  refine hi.congr' ?_
  filter_upwards with n
  rw [Pi.div_apply,slope,slope,hτ]
  simp only [Function.comp_apply]
  ring

theorem independent (h : (a,d) ∈ horizonPairs) {B : ℕ → ℝ} (hb : ∀ n, 0 < B n) :
    ∃ (E : ℕ → Exterior) (m : ℕ → ℝ), Tendsto m atTop (𝓝 muStar) ∧
      Attains E (fun n => m n+B n) a d := by
  obtain ⟨e,u,R,b,m,K,hm,hu,hr,ha,hd,hv,hm'⟩ := realize h
  have hf : Family e u R b K := ⟨hm,hu,hr⟩
  choose E α hE hp hl hi he hd' hτ hpower hm'' using
    fun n => escape (hm n).smooth (hv n) (hb n) (sq_pos_of_pos (e n).temperature.1)
  have hc : Tendsto (fun n => (e n).τ) atTop (𝓝 0) := hf.cold
  have hα : Tendsto α atTop (𝓝 1) := by
    have hh := (hc.pow 2).const_sub 1
    norm_num at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds hl hi
  refine ⟨E,m,hm',hE,hm'',?_,stable_power hc hf.power hα hτ hpower,?_,?_⟩
  · have hh := hα.mul hc
    rw [mul_zero] at hh
    exact hh.congr' (.of_forall fun n => (hτ n).symm)
  · have hh := hα.mul ha
    rw [one_mul] at hh
    exact hh.congr' (.of_forall fun n => (he n).symm)
  · exact hd.congr' (.of_forall fun n => (hd' n).symm)

end HawkingRadiation.Freedom
