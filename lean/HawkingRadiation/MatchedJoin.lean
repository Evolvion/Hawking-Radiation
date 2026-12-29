import HawkingRadiation.MatchedImpedance
import HawkingRadiation.MatchedTransport
import HawkingRadiation.MatchedInner
import HawkingRadiation.MatchedUnits

/-! # Joining the core, the matter interval and the vacuum tail -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

def scale (α β b : ℝ) := min (coreScale α β) ((1/2)/cut b)

def denominatorError (α β b k : ℝ) :=
  coreError α β k + (transportError β b + impedanceError b)*k^2

theorem tame_denominator (α β b : ℝ) : Tame (denominatorError α β b) :=
  (tame_coreError α β).add ((Tame.const _).mul (Tame.var.pow 2))

namespace Profile
variable (h : Profile e α β b δ μ)
include h

theorem scale_pos : 0 < scale α β b :=
  lt_min (coreScale_pos h.positive h.lower) (div_pos (by norm_num) h.cut_pos)

theorem control (hs : e.τ = 4*π*t) (ht : t ≤ coreScale α β) :
    Control e t b δ (scale α β b) (denominatorError α β b) := by
  have hp := h.scale_pos
  have hl : scale α β b ≤ coreScale α β := min_le_left _ _
  refine ⟨hp,hl.trans h.scale_floor,(h.shift_bound hs).trans
    (div_le_div_of_nonneg_left (by norm_num) hp hl),tame_denominator _ _ _,?_,?_,?_⟩
  · intro k hk
    exact add_nonneg (coreError_nonneg h.positive h.lower hk) (mul_nonneg
      (add_nonneg (transportError_nonneg _ _) (impedanceError_nonneg _)) (sq_nonneg _))
  · intro k D N hk w hn
    exact ⟨w.power h hs hk hn,w.difference h hs hk hn⟩
  intro k D N hk w hn hc
  have h₀ : k*t ≤ 1 :=
    ((hc.trans hl).trans h.scale_floor).trans (e.lapse_le_one le_rfl)
  have hc' : k*(t*cut b) ≤ 1/2 := by
    rw [← mul_assoc]
    exact (le_div_iff₀ h.cut_pos).mp (hc.trans (min_le_right _ _))
  have h₁ := abs_le.mp (w.static_denom h hs hk hn hc')
  have h₂ := abs_le.mp (w.transfer h hs hk h₀)
  have h₃ := abs_le.mp (h.core_row hs hk ht (hc.trans hl) w.core)
  rw [denominatorError,abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2]

theorem spherical (ht : horizonScale e ≤ coreScale α β) (ha : horizonScale e*cut b ≤ 1) :
    |sphericalPower e-approximation e δ μ| ≤
      sphericalError b (scale α β b) (denominatorError α β b)*e.τ^2 :=
  (h.control (temperature_scale e) ht).spherical h ha

end Profile

end HawkingRadiation.Matched
