import HawkingRadiation.MatchedAngularOutside
import HawkingRadiation.MatchedAngularBoost

/-! # A summable bound for every angular mode and every frequency -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

def gain (b : ℝ) := 4224*4*128*(2*b)^2
def constant (α β b : ℝ) :=
  8*(gain b)^2/α^4 + 1/(cutoff α β b)^3

variable {e : Exterior} {α β b δ μ Λ w L R B r : ℝ}
variable (h : Profile e α β b δ μ)
include h

theorem constant_nonneg : 0 ≤ constant α β b := by
  have := cutoff_pos h
  unfold constant
  positivity

theorem growth {X : Mode e Λ w} (c : Ray X b L R) (hw : 0 < w) (hΛ : 2 ≤ Λ)
    (hs : w^2 ≤ cutoff α β b*Λ) :
    α^2*Λ ≤ gain b*(w*(w+e.τ))*X.p R := by
  have hp := h.positive
  have ht := e.temperature.1
  have hΛ' : 0 ≤ Λ := by linarith
  have hi := mul_le_mul_of_nonneg_left (enhancement h c hw hΛ)
    (by positivity : 0 ≤ α*Λ)
  have he := (boost h c hΛ' hs).trans (mul_le_mul_of_nonneg_left
    (frequency h c hw hΛ) (by norm_num : (0:ℝ) ≤ 4))
  unfold gain
  linarith only [hi,mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ w+e.τ)]

theorem mode (hw : 0 < w) (hΛ : 2 ≤ Λ) (z : Scattering e Λ w B) :
    Λ^2 ≤ constant α β b*w^2*(w+e.τ)^2*(B+2*w^2) := by
  have hC := constant_nonneg h
  have hm := h.positive
  have hp := cutoff_pos h
  have ht := e.temperature.1
  have hB := z.lower
  have hB' : 0 ≤ B := le_trans (by positivity) hB
  have hΛ' : 0 < Λ := by linarith
  rcases le_total (w^2) (cutoff α β b*Λ) with hs|hs
  · obtain ⟨L,R,hc⟩ := cuts h hw hΛ'.le hs
    obtain ⟨X,hX,hq,hu⟩ := hc.column z (by linarith [hc.far,h.radius]) hw hΛ'.le
    have hc' : Ray X b L R := ⟨hc,hX,hq⟩
    have he := pow_le_pow_left₀ (by positivity) (growth h hc' hw hΛ hs) 2
    have hi := mul_le_mul_of_nonneg_left hu (sq_nonneg (gain b*(w*(w+e.τ))))
    have hh : Λ^2 ≤ 8*(gain b)^2/α^4*w^2*(w+e.τ)^2*B := by
      field_simp
      linarith only [he,hi]
    have hf : 8*(gain b)^2/α^4 ≤ constant α β b :=
      le_add_of_nonneg_right (by positivity)
    refine hh.trans ?_
    gcongr
    exact le_add_of_nonneg_right (by positivity)
  · have hh : Λ^2 ≤ 1/(cutoff α β b)^3*w^2*w^2*w^2 := by
      have hv := pow_le_pow_left₀ (by positivity) hs 3
      have hj : Λ^2 ≤ Λ^3 := pow_le_pow_right₀ (by linarith) (by decide)
      field_simp
      linarith only [hv,mul_le_mul_of_nonneg_left hj
        (by positivity : 0 ≤ (cutoff α β b)^3)]
    have hf : 1/(cutoff α β b)^3 ≤ constant α β b :=
      le_add_of_nonneg_left (by positivity)
    refine hh.trans ?_
    gcongr <;> linarith [sq_nonneg w]

end Barrier
end HawkingRadiation.Matched
