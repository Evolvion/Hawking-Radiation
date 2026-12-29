import HawkingRadiation.CutSelection
import HawkingRadiation.HeatLeadOrder

/-! # Radiation data and the two exterior wall problems

The scattering data use ordinary frequencies. Their links to negative
energy are specified by the diagonal spectral representations. The
direction of heat comparison follows from the mass equation.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

variable {e : Exterior} {t B ρ : ℝ} {D N Ns : ℝ → ℝ}

theorem Cut.out (h : Cut e t B ρ) : 1 < ρ := by linarith [h.large,h.outside]
theorem Cut.mass (h : Cut e t B ρ) : 1 ≤ e.Mg ρ :=
  (e.mass_ge_one h.out.le).trans (e.M_le_Mg h.out.le)
theorem Cut.unit (h : Cut e t B ρ) : 1 ≤ B := by linarith [h.large]
theorem Cut.pos (h : Cut e t B ρ) : 0 < t*e.Mg ρ :=
  mul_pos h.scale (zero_lt_one.trans_le h.mass)
theorem Cut.above (h : Cut e t B ρ) : t < t*ρ :=
  lt_mul_of_one_lt_right h.scale h.out
theorem Cut.radius (h : Cut e t B ρ) : 0 < t*ρ := h.scale.trans h.above

/-- Two scattering problems and their spectral representations at a cut.
No comparison of the heat kernels or powers is assumed. -/
structure CutData (e : Exterior) (t B ρ : ℝ) (D N Ns : ℝ → ℝ) : Prop where
  waves : ∀ k, 0 < k →
    ∃ (P Q : Solution (thermal e t) k (Ioi t)) (w : Wave (thermal e t) k (Ioi t)),
      Outgoing P ∧ Incoming Q ∧ Reflecting w (t*ρ) ∧ D k = P.D Q (t*ρ) ∧ N k = P.N (t*ρ)
  wall : FinitePower N
  solutions : ∀ k, 0 < k → Nonempty (WallSolution (t*e.Mg ρ) (t*ρ) k (Ns k))
  measurable : AEStronglyMeasurable Ns (volume.restrict (Ioi 0))
  diag : DiagonalBound (thermal e t) t (t*ρ) B N
  actual : Heat.Represents (t*ρ) (fun r => (thermal e t r)⁻¹) (Heat.diagonal N)
  model : Heat.Represents (t*ρ) (fun r => (schwarzschild (t*e.Mg ρ) r)⁻¹) (Heat.diagonal Ns)

theorem CutData.order (h : CutData e t B ρ D N Ns) (hc : Cut e t B ρ)
    (hi : FinitePower Ns) : luminosity Ns ≤ luminosity N := by
  have hm := Schwarzschild.speed hc.pos.le
  have ht := thermal_speed e hc.scale
  have hu : t*e.Mg ρ < t*ρ := by linarith [hc.gap,hc.pos]
  have cont {g : ℝ → ℝ} {l : ℝ} (hg : Speed g l) (hl : l < t*ρ) :
      ContinuousOn (fun r => (g r)⁻¹) (Ici (t*ρ)) :=
    fun r hr => ((hg.diff (hl.trans_le hr)).continuousAt.inv₀
      (hg.pos (hl.trans_le hr)).ne').continuousWithinAt
  rw [luminosity_integral, luminosity_integral]
  exact (Heat.continuous_speed_order hc.radius (cont hm hu) (cont ht hc.above)
    (fun _ hr => inv_pos.mpr (hm.pos (hu.trans_le hr)))
    (fun _ hr => (inv_le_inv₀ (hm.pos (hu.trans_le hr))
      (ht.pos (hc.above.trans_le hr))).mpr (thermal_speed_order _ hc.scale hc.out hr))
    h.model h.actual hi h.wall).2

/-- Spectral input for one physical exterior. The scale is fixed by
the surface gravity. The cuts can be selected after taking a sequence. -/
structure Radiation (e : Exterior) (t : ℝ) (D : ℝ → ℝ) : Prop where
  scale : e.τ = 4*π*t
  sphere : FinitePower D
  cuts : ∀ B ρ, Cut e t B ρ → ∃ N Ns, CutData e t B ρ D N Ns

theorem Radiation.positive (h : Radiation e t D) : 0 < t := by
  have hp := e.temperature.1
  rw [h.scale] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end HawkingRadiation
