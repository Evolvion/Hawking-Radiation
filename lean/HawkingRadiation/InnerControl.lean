import HawkingRadiation.InnerWeakWall

/-! # Common interface for two levels of wall accuracy -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer

structure Control (e : ℕ → Exterior) (t : ℕ → ℝ) (N : ℕ → ℝ → ℝ) (ρ π₀ : ℝ)
    (signed : Prop) where
  b : ℝ
  C : ℝ
  δ : ℕ → ℝ
  bpos : 0 < b
  Cpos : 1 ≤ C
  nonneg : ∀ᶠ n in atTop, 0 ≤ δ n
  bound : ∀ᶠ n in atTop, δ n ≤ C
  finite : ∀ᶠ n in atTop, FinitePower (N n)
  compact : ∀ k > 0, Tendsto (fun n => (N n k-1)/t n) atTop (𝓝 (π*muStar*k))
  small : Tendsto (fun n => low b (t n) (N n)/(t n)^2) atTop (𝓝 0)
  disk : ∀ᶠ n in atTop, ∀ k > 0, ∃ P : Solution (thermal (e n) (t n)) k (Ioi (t n)),
    Outgoing P ∧ N n k = P.N (t n*ρ) ∧
      Disk (t n) ρ π₀ k (N n k) b C (δ n) (P.M (t n*ρ)) ∧
      (signed → k ∈ band b (t n) → -C*k^2*(t n)^2 ≤ (P.M (t n*ρ)).re/ρ^2)

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {ρ π₀ : ℝ}

def WeakWallData.control (d : WeakWallData e t N ρ π₀) :
    Control e t N ρ π₀ True :=
  ⟨d.b,d.C,d.δ,d.bpos,d.Cpos,d.nonneg,d.bound,d.finite,d.compact,d.small,by
    filter_upwards [d.disk] with n hn
    intro k hk
    obtain ⟨P,ho,hN,hD,hf⟩ := hn k hk
    exact ⟨P,ho,hN,hD,fun _ => hf⟩⟩

def WallData.control (d : WallData e t N ρ π₀) (c : CoreLimit f t) :
    Control e t N ρ π₀ False :=
  ⟨d.b,d.C,d.δ,d.bpos,d.Cpos,d.nonneg,by
    filter_upwards [c.log_one,d.nonneg,d.rate.eventually_lt_const zero_lt_one] with n hn hd hr
    exact (le_mul_of_one_le_right hd hn).trans (hr.le.trans d.Cpos),d.finite,d.compact,d.small,by
    filter_upwards [d.disk] with n hn
    intro k hk
    obtain ⟨P,ho,hN,hD⟩ := hn k hk
    exact ⟨P,ho,hN,hD,False.elim⟩⟩

end HawkingRadiation.Inner
