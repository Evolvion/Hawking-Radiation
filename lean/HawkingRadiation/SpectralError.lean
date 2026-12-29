import HawkingRadiation.TotalSpectrum
import HawkingRadiation.Expansion

/-! # Limits in the integral norm for spectral errors -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum

/-- Small errors are integrable at all temperatures used in the limit.
The norm is with respect to dk, with any weight already included. -/
structure Vanishes (f : ℝ → ℝ → ℝ) : Prop where
  integrable : ∀ τ, IntegrableOn (f τ) (Ioi 0)
  limit : Tendsto (fun τ => ∫ k in Ioi 0, |f τ k|) (𝓝[>] (0:ℝ)) (𝓝 0)

namespace Vanishes

variable {f g : ℝ → ℝ → ℝ} {a : ℝ → ℝ} {x : ℝ}

theorem congr (h : Vanishes f) (he : ∀ τ k, f τ k = g τ k) : Vanishes g := by
  rwa [← show f = g from funext (fun τ => funext (he τ))]

theorem add (h : Vanishes f) (hg : Vanishes g) : Vanishes (fun τ k => f τ k + g τ k) := by
  have hh := h.limit.add hg.limit
  rw [add_zero] at hh
  refine ⟨fun τ => (h.integrable τ).add (hg.integrable τ),
    squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ hh⟩
  filter_upwards with τ
  have hf := h.integrable τ
  have hi := hg.integrable τ
  rw [← integral_add hf.abs hi.abs]
  exact integral_mono (hf.add hi).abs (hf.abs.add hi.abs) (fun _ => abs_add_le ..)

theorem sub (h : Vanishes f) (hg : Vanishes g) : Vanishes (fun τ k => f τ k - g τ k) := by
  have hn : Vanishes (fun τ k => -g τ k) := by
    refine ⟨fun τ => (hg.integrable τ).neg,?_⟩
    simpa only [abs_neg] using hg.limit
  simpa only [sub_eq_add_neg] using h.add hn

theorem mul (h : Vanishes f) (ha : Tendsto a (𝓝[>] 0) (𝓝 x)) :
    Vanishes (fun τ k => a τ*f τ k) := by
  refine ⟨fun τ => (h.integrable τ).const_mul _,?_⟩
  have hh := ha.abs.mul h.limit
  rw [mul_zero] at hh
  simpa only [abs_mul,integral_const_mul] using hh

theorem fixed {w : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0))
    (ha : Tendsto a (𝓝[>] 0) (𝓝 0)) :
    Vanishes (fun τ k => a τ*w k) := by
  refine ⟨fun τ => hw.const_mul _,?_⟩
  have hh := ha.abs.mul_const (∫ k in Ioi 0, |w k|)
  rw [abs_zero,zero_mul] at hh
  simpa only [abs_mul,integral_const_mul] using hh

theorem eventual (h : Vanishes f) (hi : ∀ τ, IntegrableOn (g τ) (Ioi 0))
    (he : ∀ᶠ τ in 𝓝[>] (0:ℝ), ∀ k, f τ k = g τ k) : Vanishes g := by
  refine ⟨hi,h.limit.congr' ?_⟩
  filter_upwards [he] with τ hτ
  simp only [hτ]

end Vanishes
end HawkingRadiation.Spectrum
