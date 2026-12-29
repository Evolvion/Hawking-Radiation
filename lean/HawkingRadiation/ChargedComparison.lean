import HawkingRadiation.SpectralTests
import HawkingRadiation.ChargedShape

/-! # Physical band and quantile comparisons at the sharp first slope -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Cold

open HawkingRadiation.Uniform Spectrum

variable {e : ℕ → Exterior} (h : Cold e)
variable {D E : Exterior → ℝ → ℝ} (hd : channel D) (hr : channel E)
variable (he : Tendsto (slope e (Angular.power ∘ e)) atTop (𝓝 sigmaStar))

include h hd he in
theorem channel_limit :
    SpectralLimit (fun n => (e n).τ) (D ∘ e) muStar AStar := by
  rcases hd with rfl | rfl
  · exact (h.angular_rigidity he).1
  · exact (h.angular_rigidity he).2

include h hr in
theorem charged_limit :
    SpectralLimit (fun n => (e n).τ) (fun n => E (Charged.exterior (e n).τ)) 2 1 :=
  hr.charged_shape.linear h (fun n => (e n).temperature.1)

include h hd he hr

/-- A uniform strict comparison, including frequency windows that vary
along the sequence and disjoint unions of measurable windows. -/
theorem charged_windows (S : ℕ → Set ℝ) (hs : ∀ n, S n ⊆ Ioi 0)
    (hm : ∀ n, MeasurableSet (S n)) {δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ᶠ n in atTop, δ ≤ ∫ k in S n, k*p k) :
    ∀ᶠ n in atTop, (∫ k in S n, D (e n) k*p k) + 0.01*(e n).τ*δ <
      ∫ k in S n, E (Charged.exterior (e n).τ) k*p k :=
  (h.channel_limit hd he).moving_windows (h.charged_limit hr) S hs hm hδ hb

theorem charged_window {S : Set ℝ} (hs : S ⊆ Ioi 0) (hm : MeasurableSet S)
    (hp : 0 < volume S) :
    ∀ᶠ n in atTop, (∫ k in S, D (e n) k*p k) <
      ∫ k in S, E (Charged.exterior (e n).τ) k*p k :=
  (h.channel_limit hd he).fixed_window (h.charged_limit hr) hs hm hp

/-- For either physical spectrum the quantiles are lower than charged
quantiles at the same temperature. Every fixed quantile ratio is higher. -/
theorem charged_quantiles {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1)
    (huv : u < v) :
    ∀ᶠ n in atTop,
      let X := energyQuantile (D (e n))
      let Y := energyQuantile (E (Charged.exterior (e n).τ))
      X u < Y u ∧ X v < Y v ∧ Y v / Y u < X v / X u :=
  (h.channel_limit hd he).quantile_pair (h.charged_limit hr) hu hv huv
    (fun n => energy_spec (hd.density (e n)) hu) (fun n => energy_spec (hd.density (e n)) hv)
    (fun n => energy_spec (hr.density (Charged.exterior (e n).τ)) hu)
    (fun n => energy_spec (hr.density (Charged.exterior (e n).τ)) hv)

end HawkingRadiation.Cold
