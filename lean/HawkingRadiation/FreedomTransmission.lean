import HawkingRadiation.FreedomCommon

/-! # Two-sided transmission bounds, uniform in the physical frequency -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {g f : ℝ → ℝ} {a s t k C : ℝ}

theorem compare_inverse {X Y S p : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (ht : 0 < t) (ha : t < a) (hp : 0 < p) (hp' : p ≤ a)
    (hl : (t/a)^4*S+2*k^2*t^2 ≤ X⁻¹) (hu : Y⁻¹ ≤ S+2*k^2*p^2) :
    X ≤ (a/t)^4*Y := by
  have ha₀ := ht.trans ha
  have he : Y⁻¹ ≤ (a/t)^4*X⁻¹ := by
    refine hu.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hl (by positivity)))
    rw [mul_add,← mul_assoc,← mul_pow,div_mul_div_cancel₀ ht.ne',div_self ha₀.ne',
      one_pow,one_mul]
    have hj := pow_le_pow_left₀ (mul_pos hp ht).le (mul_le_mul hp' ha.le ht.le ha₀.le) 2
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hj (sq_nonneg k)]
  field_simp at he ⊢
  linarith only [he]

theorem Scale.pair (h : Scale g f t s a C) {D E : ℝ → ℝ} (hg : Speed g t) (hf : Speed f s)
    (hd : PhysicalSpectrum g t D) (he : PhysicalSpectrum f s E) (hk : 0 < k) :
    D k ≤ (a/t)^4*E (k*C) ∧ E (k*C) ≤ (a/(s*C))^4*D k := by
  obtain ⟨P,Q,ho,hi,_⟩ := hd k hk
  have hc := h.factor
  have hk' := mul_pos hk hc
  obtain ⟨U,V,hu,hv,_⟩ := he (k*C) hk'
  rw [hd.eq_wave hg h.left hk ho hi h.lo,he.eq_wave hf h.right hk' hu hv h.hi]
  have h₁ := inv_bounds ho hi h.left hk h.lo
  have h₂ := inv_bounds hu hv h.right hk' h.hi
  rw [← h.same_row ho hu,div_div_eq_mul_div,
    show 2*(k*C)^2*s^2 = 2*k^2*(s*C)^2 by ring] at h₂
  have hp := mul_pos h.right hc
  have ha := (lt_div_iff₀ hc).mp h.hi
  have hx := D_pos ho hi h.left hk h.lo
  have hy := D_pos hu hv h.right hk' h.hi
  exact ⟨compare_inverse hx hy h.left h.lo hp ha.le h₁.1 h₂.2,
    compare_inverse hy hx hp ha h.left h.lo.le h₂.1 h₁.2⟩

namespace Match

variable {e : Exterior} {u R b : ℝ} (h : Match e u R b)

def dilation (e : Exterior) (u R : ℝ) := e.τ*R/u

include h

theorem dilation_pos : 0 < dilation e u R :=
  div_pos (mul_pos e.temperature.1 (lt_of_lt_of_le (by norm_num) h.radius.1)) h.positive

theorem convert_scale :
    horizonScale (reference u)*dilation e u R = horizonScale e*R := by
  rw [horizonScale,h.temp,horizonScale,dilation]
  have hu := h.positive
  field_simp

theorem thermal_scale :
    Scale (thermal e (horizonScale e)) (thermal (reference u) (horizonScale (reference u)))
      (horizonScale e) (horizonScale (reference u)) (horizonScale e*b) (dilation e u R) := by
  have ht := horizonScale_pos e
  have hs := horizonScale_pos (reference u)
  have hc := h.dilation_pos
  refine ⟨ht,hs,hc,lt_mul_of_one_lt_right ht h.join.1,
    (lt_div_iff₀ hc).mpr (by rw [h.convert_scale]; exact mul_lt_mul_of_pos_left h.before ht),?_⟩
  intro x hx
  have hh := h.outside (x/horizonScale e) ((le_div_iff₀ ht).mpr (by linarith))
  rw [thermal,thermal,Exterior.g,hh.1,hh.2.1,Exterior.g,div_div,div_div,mul_comm (dilation e u R),
    h.convert_scale]

theorem transmission (hk : 0 < k) :
    let l := k*dilation e u R
    exteriorSpectrum e k ≤ b^4*exteriorSpectrum (reference u) l ∧
      exteriorSpectrum (reference u) l ≤ (b/R)^4*exteriorSpectrum e k := by
  have ht := horizonScale_pos e
  have he := h.thermal_scale.pair (thermal_speed _ ht) (thermal_speed _ (horizonScale_pos _))
    (exteriorSpectrum_physical e) (exteriorSpectrum_physical (reference u)) hk
  rwa [mul_div_cancel_left₀ _ ht.ne',h.convert_scale,mul_div_mul_left _ _ ht.ne'] at he

end Match
end HawkingRadiation.Freedom
