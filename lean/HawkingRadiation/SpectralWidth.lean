import HawkingRadiation.ChargedComparison

/-! # Quantile shifts in either minimizing channel -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open HawkingRadiation.Uniform Spectrum

theorem charged_dilation {k : ℝ} (hk : 0 < k) :
    linearDensity 2 1 k = -deriv (fun x => x*p x) k := by
  change _ = -deriv flux k
  rw [linearDensity,slope_eq_cost,charged_slope,(hasDerivAt_flux hk).deriv,correction_RN,b]
  ring

namespace channel

variable {e : ℕ → Exterior} {D E : Exterior → ℝ → ℝ} (hd : channel D)
  (h : Cold e) (he : Tendsto (slope e (luminosity ∘ D ∘ e)) atTop (𝓝 sigmaStar))
include hd h he

theorem rigidity : SpectralLimit (fun n => (e n).τ) (D ∘ e) muStar AStar := by
  rcases hd with rfl | rfl
  · exact (h.rigidity he).2.2
  · simp only [Function.comp_def,Angular.total_luminosity] at he
    exact (h.angular_rigidity he).2

theorem width {u v : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) (hv : v ∈ Ioo (0:ℝ) 1) (huv : u < v) :
    let x := quantile u hu
    let y := quantile v hv
    let c := widthSlope muStar AStar x y
    0 < c ∧
    Tendsto (fun n => ((energyQuantile (D (e n)) v / energyQuantile (D (e n)) u) /
      (y/x) - 1) / (e n).τ) atTop (𝓝 c) :=
  ⟨widthSlope_pos muStar_lt (quantile_spec hu).1 (quantile_lt hu hv huv),
    (hd.rigidity h he).interquantile_limit hu hv
      (fun n => energy_spec (hd.density (e n)) hu) (fun n => energy_spec (hd.density (e n)) hv)⟩

theorem shift {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
    let x := quantile u hu
    let c := quantileSlope muStar AStar x
    c ∈ Ioo 0.979 0.989 ∧
      Tendsto (fun n => (energyQuantile (D (e n)) u / x - 1)/(e n).τ) atTop (𝓝 c) :=
  ⟨quantile_enclosure (quantile_spec hu).1,
    (hd.rigidity h he).quantile_limit hu (fun n => energy_spec (hd.density (e n)) hu)⟩

theorem band (hr : channel E) {S : Set ℝ} (hs : S ⊆ Ioi 0) (hm : MeasurableSet S)
    (hp : 0 < volume S) :
    ∀ᶠ n in atTop, (∫ k in S, D (e n) k*p k) <
      ∫ k in S, E (Charged.exterior (e n).τ) k*p k :=
  (hd.rigidity h he).fixed_window (h.charged_limit hr) hs hm hp

end channel

end HawkingRadiation
