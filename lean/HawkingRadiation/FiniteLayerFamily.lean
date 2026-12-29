import HawkingRadiation.FiniteLayerInterpolation
import HawkingRadiation.FiniteLayerFixed
import HawkingRadiation.FiniteLayerExterior
import HawkingRadiation.FiniteLayerParams

/-! # Smooth exteriors for the three finite comparisons -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace HawkingRadiation.FiniteLayer

namespace Data

def profile (p : Data) : ℝ → ℝ := p.exists_solution.choose
theorem solves (p : Data) : p.Solves p.profile := p.exists_solution.choose_spec
def model (p : Data) : Exterior := p.solves.exterior

theorem physical (p : Data) :
    Layer.Smooth p.model ∧ p.model.asymptotic ∧ p.model.τ = p.temp :=
  ⟨p.solves.smooth,p.solves.asymptotic,p.solves.temperature⟩

theorem model_affine {p l h : Data} {r w : ℝ}
    (hl : p.A = l.A) (hh : p.A = h.A) (hw : w ∈ Icc (0:ℝ) 1)
    (hq : p.q = (1-w)*l.q+w*h.q) (hr : 0 < r) :
    p.model.g r = (1-w)*l.model.g r+w*h.model.g r := by
  let D := Interpolation.blend w l.profile h.profile
  have hd : p.Solves D := Interpolation.solves_blend hl hh hw hq l.solves h.solves
  have he : p.H p.profile r = p.H D r := by
    refine congrArg (fun x => x/p.A r^2) (intervalIntegral.integral_congr ?_)
    intro x hx
    dsimp only
    rw [p.solves.unique hd (Interpolation.positive_interval hr hx)]
  change p.A r * (p.H p.profile r/r) =
    (1-w)*(l.A r * (l.H l.profile r/r)) + w*(h.A r * (h.H h.profile r/r))
  rw [he,Interpolation.H_blend hl hh l.solves.cont h.solves.cont w hr,← hl,← hh]
  ring

end Data

def inside : Exterior := hot.model
theorem inside_physical :
    Layer.Smooth inside ∧ inside.asymptotic ∧ inside.τ = 9/10 :=
  ⟨hot.physical.1,hot.physical.2.1,hot.physical.2.2.trans hot_temp⟩

/-- Extend outside the range by a fixed profile, only to simplify statements. -/
def outerModel (L τ : ℝ) :=
  if ht : τ ∈ Icc (0.056:ℝ) 0.0568 then
    if hl : L ∈ Icc (0:ℝ) 0.002 then (outer τ L ht hl).model else inside
  else inside

variable {L τ r : ℝ}

theorem outer_eq (hl : L ∈ Icc (0:ℝ) 0.002) (ht : τ ∈ Icc (0.056:ℝ) 0.0568) :
    outerModel L τ = (outer τ L ht hl).model := by
  rw [outerModel,dite_eq_left ht,dite_eq_left hl]

theorem outer_physical (hl : L ∈ Icc (0:ℝ) 0.002) (ht : τ ∈ Icc (0.056:ℝ) 0.0568) :
    Layer.Smooth (outerModel L τ) ∧ (outerModel L τ).asymptotic ∧ (outerModel L τ).τ = τ := by
  rw [outer_eq hl ht]
  obtain ⟨hs,ha,he⟩ := (outer τ L ht hl).physical
  exact ⟨hs,ha,he.trans (outer_temp τ L ht hl)⟩

def ratio (τ : ℝ) := (τ-0.056)/(0.0568-0.056)

theorem speed_affine (hl : L ∈ Icc (0:ℝ) 0.002)
    (ht : τ ∈ Icc (0.056:ℝ) 0.0568) (hr : 0 < r) :
    (outerModel L τ).g r =
      (1-ratio τ)*(outerModel L 0.056).g r+ratio τ*(outerModel L 0.0568).g r := by
  have hw : ratio τ ∈ Icc (0:ℝ) 1 := by
    unfold ratio
    have hh : (0:ℝ) < 0.0568-0.056 := by norm_num
    exact ⟨div_nonneg (sub_nonneg.mpr ht.1) hh.le,
      (div_le_iff₀ hh).mpr (by rw [one_mul]; exact sub_le_sub_right ht.2 _)⟩
  rw [outer_eq hl ht,outer_eq hl (by norm_num : (0.056:ℝ) ∈ Icc (0.056:ℝ) 0.0568),
    outer_eq hl (by norm_num : (0.0568:ℝ) ∈ Icc (0.056:ℝ) 0.0568)]
  refine Data.model_affine rfl rfl hw ?_ hr
  change 1-τ/exp (-L) = (1-ratio τ)*(1-0.056/exp (-L))+ratio τ*(1-0.0568/exp (-L))
  unfold ratio
  ring

theorem speed_continuous (hl : L ∈ Icc (0:ℝ) 0.002) :
    ContinuousOn (fun p : ℝ × ℝ => (outerModel L p.1).g p.2)
      (Icc (0.056:ℝ) 0.0568 ×ˢ Ioi 1) := by
  have hg (u : ℝ) : ContinuousOn (fun p : ℝ × ℝ => (outerModel L u).g p.2)
      (Icc (0.056:ℝ) 0.0568 ×ˢ Ioi 1) :=
    fun z hz => (((outerModel L u).dg hz.2).continuousAt.comp
      (x := z) continuousAt_snd).continuousWithinAt
  have hw : ContinuousOn (fun p : ℝ × ℝ => ratio p.1) (Icc (0.056:ℝ) 0.0568 ×ˢ Ioi 1) := by
    unfold ratio
    fun_prop
  refine (((continuousOn_const (c := (1:ℝ))).sub hw).mul (hg 0.056) |>.add
    (hw.mul (hg 0.0568))).congr ?_
  exact fun _ hx => speed_affine hl hx.1 (zero_lt_one.trans hx.2)

end HawkingRadiation.FiniteLayer
