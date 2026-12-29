import HawkingRadiation.AngularCore

/-! # Angular attainment from the radial equations

The estimate is global in frequency. There is no separate high-frequency
remainder to integrate, and no small-parameter interchange with the sum. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

open HawkingRadiation.Uniform

def eigen (l : ℕ) := (l:ℝ)*(l+1:ℝ)

def Physical (e : Exterior) (s : Spectrum) : Prop :=
  ∀ l, 1 ≤ l → ∀ w, 0 < w → ∃ B, Nonempty (Scattering e (eigen l) w B) ∧
    s.Γ l w = 4*w^2/(B+2*w^2)

def constant (α : ℝ) :=
  8*(768*32*288)^2/α^4 + 10000^3/α^6

lemma constant_nonneg (α : ℝ) : 0 ≤ constant α := by unfold constant; positivity

variable {e : Exterior} {α δ μ w Λ B : ℝ} {s : Spectrum}

lemma Scattering.bound (z : Scattering e Λ w B) (h : Matched e α δ μ)
    (hw : 0 < w) (hΛ : 2 ≤ Λ) :
    Λ^2 ≤ constant α*w^2*(w+e.τ)^2*(B+2*w^2) := by
  have hC := constant_nonneg α
  have hp := h.positive
  have ht := e.temperature.1
  have hB := z.lower
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  have hΛ' : 0 < Λ := by linarith
  rcases le_total (w^2) (α^2/10000*Λ) with hs|hs
  · obtain ⟨L,R,hc⟩ := h.turning hw hΛ hs
    obtain ⟨X,hX,hq,hu⟩ := hc.transfer hΛ'.le hw z
    have hc' : Column X L R := ⟨hc,hX,hq⟩
    have he := pow_le_pow_left₀ (by positivity) (hc'.growth h hw hΛ hs) 2
    have hi := mul_le_mul_of_nonneg_left hu
      (sq_nonneg ((768*32*288)*(w*(w+e.τ))))
    have hh : Λ^2 ≤ 8*(768*32*288)^2/α^4*w^2*(w+e.τ)^2*B := by
      field_simp
      linarith only [he,hi]
    refine hh.trans ?_
    have hf : 8*(768*32*288:ℝ)^2/α^4 ≤ constant α :=
      le_add_of_nonneg_right (by positivity)
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hh : Λ^2 ≤ 10000^3/α^6*w^2*w^2*w^2 := by
      have hu := pow_le_pow_left₀ (by positivity) hs 3
      have hc : Λ^2 ≤ Λ^3 := pow_le_pow_right₀ (by linarith) (by decide)
      field_simp at hu ⊢
      linarith only [hu,mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ α^6)]
    have hf : (10000:ℝ)^3/α^6 ≤ constant α :=
      le_add_of_nonneg_left (by positivity)
    refine hh.trans ?_
    gcongr <;> linarith [sq_nonneg w]

theorem Physical.bound (hs : Physical e s) (h : Matched e α δ μ) : Bound s (constant α) e.τ := by
  intro l hl w hw
  have hl' : 1 ≤ (l:ℝ) := by exact_mod_cast hl
  have hl₀ : 0 < (l:ℝ) := zero_lt_one.trans_le hl'
  have he : 2 ≤ eigen l := by unfold eigen; nlinarith
  obtain ⟨B,⟨z⟩,hz⟩ := hs l hl w hw
  have hb : 0 < B+2*w^2 := by linarith [z.lower,sq_pos_of_pos hw]
  rw [D,hz,div_right_comm,div_self (by positivity),div_le_div_iff₀ hb (by positivity),one_mul]
  refine le_trans ?_ (z.bound h hw he)
  rw [show (l:ℝ)^4 = ((l:ℝ)^2)^2 by ring]
  exact pow_le_pow_left₀ (sq_nonneg _) (by unfold eigen; nlinarith) 2

theorem reference_bound {Γ : Exterior → Spectrum}
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Physical (reference τ) (Γ (reference τ))) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Bound (Γ (reference τ)) (constant (AStar/2)) (reference τ).τ := by
  filter_upwards [h,reference_matching] with τ hh hm
  obtain ⟨δ,μ,he⟩ := hm
  exact hh.bound he

theorem reference_quartic {Γ : Exterior → Spectrum}
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Physical (reference τ) (Γ (reference τ))) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ),
    totalP Γ (reference τ)-luminosity (exteriorSpectrum (reference τ)) ≤
      factor*constant (AStar/2)*τ^4*budget := by
  filter_upwards [reference_bound h,reference_temperature] with τ hh ht
  have hu := hh.power (constant_nonneg _)
  rw [ht] at hu
  rw [totalP,add_sub_cancel_left]
  exact hu

theorem reference_limit {Γ : Exterior → Spectrum}
    (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Physical (reference τ) (Γ (reference τ))) :
    Tendsto (fun τ => (totalP Γ (reference τ) - luminosity (exteriorSpectrum (reference τ)))/τ^2)
      (𝓝[>] 0) (𝓝 0) :=
  reference_limit_of_bound (constant_nonneg _) (reference_bound h)

end HawkingRadiation.Angular
