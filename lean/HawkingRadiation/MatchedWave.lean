import HawkingRadiation.ReferenceWaveShift
import HawkingRadiation.ReferenceWaveOuterWall
import HawkingRadiation.MatchedProfile

/-! # Incoming and outgoing rows at the end of the matched region -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat

def cut (b : ℝ) := 6*b

def shiftedAt {e : Exterior} {t k : ℝ} (Q : Solution (thermal e t) k (Ioi t)) (r : ℝ) :=
  Q.field (t*r) + ((r^2*k*t*ReferenceWave.lead e.g r : ℝ) : ℂ)*Q.velocity (t*r)

/-- The same physical pair at radius 12 and beyond the matter region.
The auxiliary reflecting densities at the two cuts may differ. -/
structure Row (e : Exterior) (t b k D N : ℝ) where
  coreN : ℝ
  core : ReferenceWave.AtCut e t k D coreN
  w : Wave (thermal e t) k (Ioi t)
  reflect : Reflecting w (t*cut b)
  spectrum : core.P.D core.Q (t*cut b) = D
  density : core.P.N (t*cut b) = N

namespace Row
variable {e : Exterior} {t b k D N : ℝ} (w : Row e t b k D N)

def z := w.core.Q.field (t*cut b)
def v := w.core.Q.velocity (t*cut b)
def M := w.core.P.M (t*cut b)
def d := Complex.normSq (w.z + w.M*w.v)

theorem shift_twelve : shiftedAt w.core.Q 12 = w.core.target := by
  unfold shiftedAt ReferenceWave.AtCut.target ReferenceWave.AtCut.z
    ReferenceWave.AtCut.v ReferenceWave.static
  norm_num

end Row

variable {e : Exterior} {α β b t δ μ r : ℝ}

namespace Profile
variable (h : Profile e α β b δ μ)
include h

theorem cut_ge : 12 ≤ cut b := by unfold cut; linarith [h.radius]
theorem cut_pos : 0 < cut b := by linarith [h.cut_ge]
theorem time (hs : e.τ = 4*π*t) : 0 < t :=
  pos_of_mul_pos_right (show 0 < 4*π*t by
    rw [← hs,h.temperature]
    exact mul_pos h.charge.1 (h.positive.trans_le h.floor)) (by positivity)
theorem inside (hs : e.τ = 4*π*t) : t < t*cut b :=
  lt_mul_of_one_lt_right (h.time hs) (by linarith [h.cut_ge])
theorem gap (hs : e.τ = 4*π*t) : 6*(t*μ) ≤ t*cut b := by
  unfold cut
  linarith only [mul_lt_mul_of_pos_left h.mass_lt (h.time hs)]
theorem outside (hs : e.τ = 4*π*t) : t*μ < t*cut b := by
  linarith only [h.gap hs,mul_pos (h.time hs) h.mass_pos]
theorem exact_tail (hs : e.τ = 4*π*t) (hr : t*cut b ≤ r) :
    thermal e t r = schwarzschild (t*μ) r := by
  have ht := h.time hs
  have hh := (le_div_iff₀' ht).mpr hr
  have hx := h.tail (r/t) (by unfold cut at hh; linarith [h.radius])
  rw [thermal,Exterior.g,hx.1,hx.2,one_mul,schwarzschild,div_div_eq_mul_div]
  ring

theorem half (hs : e.τ = 4*π*t) (hr : t*cut b ≤ r) :
    1/2 ≤ thermal e t r := by
  rw [h.exact_tail hs hr,schwarzschild]
  have hp := ((h.time hs).trans (h.inside hs)).trans_le hr
  have hh := (div_le_iff₀ hp).mpr (show t*μ ≤ 1/2*r by
    linarith [h.gap hs,mul_pos (h.time hs) h.mass_pos])
  linarith

end Profile
end HawkingRadiation.Matched
