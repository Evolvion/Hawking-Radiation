import HawkingRadiation.DensityCoreCompact

/-! # The mixed-coordinate comparison on a fixed radial interval

Both trajectories are constructed by inversion. The reference
contribution and the error on the short radial interval are computed
from the actual trajectories. Only the compact speed rate, lapse rate
and the independent wave comparison are inputs beyond the first-order
core limits.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {a ρ π₀ : ℝ} {F : Exterior → ℝ}

def paths (ρ π₀ : ℝ) (e : ℕ → Exterior) (t : ℕ → ℝ) (n : ℕ) :=
  path ρ π₀ (t n) (e n)

theorem path_limit (hl : CoreLimit e t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (ht : ∀ᶠ n in atTop, (f n).τ = 4*π*t n)
    (ha : 0 < a) (hh : ∀ᶠ n in atTop, Floor ρ a (f n)) :
    ∀ᶠ n in atTop, Core (f n) (t n) (startSeq ρ π₀ f t n) (paths ρ π₀ f t n) := by
  have hu := hl.cold.mul_const (|π₀|+ρ/a)
  rw [zero_mul] at hu
  filter_upwards [hh,ht,hu.eventually_lt_const zero_lt_one] with n hn htn hw
  have hp := scale_pos hl.scale n
  apply mixedRadius_core htn
  refine ⟨hp.trans_le (start_ge _ hp hρ hπ),?_⟩
  have hx : (101/100:ℝ) ∈ Icc (101/100) ρ := ⟨le_rfl,by linarith⟩
  exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (harmonic_bound π₀ ha hn hx)) hp.le).trans hw.le

theorem Fixed.paths (h : Fixed e t ρ) (hl : CoreLimit e t)
    (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀) :
    (∀ᶠ n in atTop, Core (e n) (t n) (startSeq ρ π₀ e t n) (Density.paths ρ π₀ e t n)) ∧
    (∀ᶠ n in atTop, Core (refs e n) (t n) (startSeq ρ π₀ (refs e) t n)
      (Density.paths ρ π₀ (refs e) t n)) := by
  have hh := h.floors hl hρ
  have ha := half_pos floorValue_pos
  have ht := (cold_scale hl.cold hl.scale).eventually reference_temperature
  exact ⟨path_limit hl hρ hπ (Eventually.of_forall hl.scale) ha (hh.mono fun _ hn => hn.1),
    path_limit hl hρ hπ (ht.mono fun n hn => hn.trans (hl.scale n)) ha
      (hh.mono fun _ hn => hn.2)⟩

/-- At quadratic order the only geometric rates required here are a
uniform rate for g on [1.01,ρ] and the rate for one lapse ratio. -/
theorem Fixed.comparison (h : Fixed e t ρ) (hl : CoreLimit e t) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0))
    (hw : WaveDifference e t F ρ
      (fun n => inner ρ π₀ (t n) (e n))
      (fun n => inner ρ π₀ (t n) (reference (e n).τ))) :
    Lower (fun n => (F (e n)-F (reference (e n).τ)-t n*remainder (e n) ρ)/(t n)^2) 0 := by
  obtain ⟨hc,hg⟩ := h.paths hl hρ hπ
  have hm := h.matching hl hρ hπ hr
    ((hc.and hg).mono fun _ hn => ⟨hn.1.start.2,hn.2.start.2⟩)
  intro x hx
  by_contra hb
  obtain ⟨φ,P,B,hφ,hbad,hB,hp,hq⟩ := h.outer hl hρ hπ (not_eventually.mp hb)
  have he := hl.subseq hφ
  have hd : WaveDifference (e ∘ φ) (t ∘ φ) F ρ
      (fun n => inner ρ π₀ (t (φ n)) (e (φ n)))
      (fun n => inner ρ π₀ (t (φ n)) (reference (e (φ n)).τ)) :=
    fun z hz => hφ.eventually (hw z hz)
  unfold Matching at hm
  have hu := Density.comparison (r := Density.paths ρ π₀ e t ∘ φ)
    (R := Density.paths ρ π₀ (refs e) t ∘ φ) he hρ
    (hφ.eventually hc) (hφ.eventually hg) hB hp hq (hr.comp hφ) (hm.comp hφ) hd
  obtain ⟨n,hn⟩ := (hu x hx).exists
  exact hbad n hn

end HawkingRadiation.Density
