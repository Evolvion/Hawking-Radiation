import HawkingRadiation.ChargedReplacement
import HawkingRadiation.MatchedTransportStatic

/-! # Uniform charged-core row estimate for the matched family -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer ReferenceWave ReferenceWave.Inner

def coreScale (α β : ℝ) := min α (β/144)

theorem coreScale_pos {α β : ℝ} (ha : 0 < α) (hb : 0 < β) : 0 < coreScale α β :=
  lt_min ha (by positivity)

/-- The last term controls the terminal row at radius 12. Its optical
length is bounded by the exterior speed floor, without a mass bound. -/
def coreError (α β k : ℝ) :=
  integratedC (coreScale α β) k +
    (69120*(middleC (coreScale α β))^2+(12/β)^2)*k^2

theorem tame_coreError (α β : ℝ) : Tame (coreError α β) :=
  (Charged.tame_integrated _).add ((Tame.const _).mul (Tame.var.pow 2))

theorem coreError_nonneg {α β k : ℝ} (ha : 0 < α) (hb : 0 < β) (hk : 0 < k) :
    0 ≤ coreError α β k := by
  have := coreScale_pos ha hb
  unfold coreError integratedC c₂ c₁ c₀ farC slow fast phaseC coreC middleC
  positivity

namespace Profile

variable {e : Exterior} {α β b t δ μ k D N : ℝ} (h : Profile e α β b δ μ)
include h

theorem scale_floor : coreScale α β ≤ e.A 1 := (min_le_left _ _).trans h.floor

variable (hs : e.τ = 4*π*t)
include hs

private theorem core_data : Charged.CoreData e t (coreScale α β) δ β := by
  have ht : 0 < t := by
    have hu := e.temperature.1
    rw [hs] at hu
    exact pos_of_mul_pos_right hu (by positivity)
  have hc : coreScale α β ≤ β/144 := min_le_right _ _
  refine ⟨coreScale_pos h.positive h.lower,h.scale_floor.trans (e.lapse_le_one le_rfl),
    h.scale_floor,h.charge,h.temperature.symm.trans hs,h.core,?_,?_,ht⟩
  · intro r hr
    exact le_trans (by linarith [h.lower]) (h.travel_floor hr)
  intro x hx
  have hh : 2 ≤ x/t := (le_div_iff₀ ht).mpr (by linarith)
  exact (half_le_self h.lower.le).trans (h.travel_floor hh)

theorem shift_bound : |shift e t δ| ≤ 14/coreScale α β :=
  (h.core_data hs).shift_bound

theorem core_row (hk : 0 < k) (ht : t ≤ coreScale α β) (hc : k*t ≤ coreScale α β)
    (w : AtCut e t k D N) :
    |1-Complex.normSq w.target - t*(Throat.loss k/e.A 1) -
      drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤ coreError α β k*t^2 := by
  let p : Charged.Probe e t k D N := ⟨w⟩
  have h₀ := h.core_data hs
  have hf := hc.trans (min_le_right _ _)
  have hp := h₀.time
  have hu := mul_le_mul_of_nonneg_right (Charged.integrated p h₀ hk hf ht) hp.le
  conv_lhs at hu => rhs; rw [← abs_of_pos hp]
  rw [← abs_mul,(p.identity h₀).2,sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hu
  have hv := p.edge_variation h₀ hk hf
  have he : |static e k t| ≤ (12/β)*k*t := by
    have hb := h.lower
    have hl := (h.travel_controlled (r := 12) (by norm_num)).2
    rw [static,abs_of_nonneg (mul_nonneg (by positivity) hl.1)]
    exact (mul_le_mul_of_nonneg_left hl.2 (by positivity : 0 ≤ 144*k*t)).trans_eq (by field_simp; norm_num)
  have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at hh
  rw [coreError,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,hh,sq_nonneg (static e k t)]

end Profile
end HawkingRadiation.Matched
