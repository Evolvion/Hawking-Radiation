import HawkingRadiation.AdjointLoss
import HawkingRadiation.Optimum

/-! # The unavoidable loss for the incoming wave

The argument is pointwise in frequency. All positive ceilings B on
the limiting lapse are allowed, so a sequence with bounded first-order
cost cannot have zero limiting lapse.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

namespace Throat

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {R : ℕ → ℝ → ℝ} {A B k : ℝ}

/-- The outer optical distance between the moving wall and d tends to zero. -/
structure Flight (e : ℕ → Exterior) (t d ρ : ℕ → ℝ) : Prop where
  short : ∃ (z : ℕ → ℝ) (Y : ℕ → ℝ → ℝ), Tendsto z atTop (𝓝 0) ∧
    ∀ n, 0 ≤ z n ∧ (e n).Inward (t n) (ρ n) (z n) (Y n) ∧ Y n (z n) = d n

theorem Flight.inside (h : Flight e t d ρ) (n : ℕ) : d n ∈ Ioc 1 (ρ n) := by
  obtain ⟨z,Y,_,hs⟩ := h.short
  rw [← (hs n).2.2]
  exact (hs n).2.1.region _ (right_mem_Icc.mpr (hs n).1)

theorem Match.incoming_floor (h : Match e t d R A) (hf : Flight e t d ρ)
    (Q : ∀ n, Solution (thermal (e n) (t n)) k (Ioi (t n)))
    (hi : ∀ n, Incoming (Q n)) (hk : 0 < k) (hB : 0 < B) (hAB : A ≤ B) :
    Lower (fun n => (1 - Complex.normSq ((Q n).field (t n*ρ n)))/t n) (loss k/B) := by
  obtain ⟨z,Y,hz,hs⟩ := hf.short
  let ε n := Transfer.error k (z n) (d n)
  have he : Tendsto ε atTop (𝓝 0) := by
    have hu := ((((hz.const_mul k).add ((h.radius.sub_const 1).const_mul 2)).const_mul 2).sqrt).const_mul 4
    simpa only [ε, Transfer.error, mul_zero, sub_self, add_zero, Real.sqrt_zero] using hu
  have hh (n : ℕ) := (hi n).retained_loss hk (hs n).1 (hs n).2.1 (hs n).2.2 (h.orbit n)
  exact (h.frequency_floor hB hAB hk he (fun n => (hh n).1)).mono
    (Eventually.of_forall fun n => (hh n).2)

theorem loss_weight_integrable : IntegrableOn (fun k => loss k * weight k) (Ioi 0) := by
  by_contra hn
  exact throat_pos.ne ((integral_undef hn).symm.trans average_loss)

theorem weighted_loss (B : ℝ) :
    (∫ k in Ioi 0, (loss k / B) * weight k) = (12*π - 2*Support.seriesMoment) / B := by
  simp_rw [div_mul_eq_mul_div]
  rw [integral_div]
  exact congrArg (· / B) average_loss

end Throat
end HawkingRadiation
