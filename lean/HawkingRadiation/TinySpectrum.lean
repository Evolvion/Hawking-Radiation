import HawkingRadiation.TinyPhysical
import HawkingRadiation.TinyCompact
import HawkingRadiation.ImpedanceWall

/-! # The canonical physical power and arbitrary tiny-wall spectra -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.TinyWall

open Transfer HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {J : ℕ → ℕ} {K L ε : ℝ} (h : TinyWall e (horizonScale ∘ e) J)

include h

theorem physical_relative (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {N : ℝ → ℝ},
      Uniform.Weyl.SpectrumData (thermal (e n) (horizonScale (e n))) (horizonScale (e n))
        (dyad (J n)) N → ∀ k ∈ Icc L K, N k ≤ (1+ε)*exteriorSpectrum (e n) k := by
  filter_upwards [h.relative hL hK hε] with n hn N hN k hk
  have hp := hL.trans_le hk.1
  obtain ⟨P,ho,he⟩ := hN.waves k hp
  obtain ⟨w,hw⟩ := hN.reflect_wave k
  have hD := exteriorSpectrum_physical (e n)
  obtain ⟨_,Q,_,hi,_⟩ := hD k hp
  rw [he,hD.eq_wave hN.speed (horizonScale_pos (e n)) hp ho hi hN.start]
  exact hn k hk P Q w ho hi hw

theorem physical_absolute (hL : 0 < L) (hK : 0 < K) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {N : ℝ → ℝ},
      Uniform.Weyl.SpectrumData (thermal (e n) (horizonScale (e n))) (horizonScale (e n))
        (dyad (J n)) N → ∀ k ∈ Icc L K, N k - ε ≤ exteriorSpectrum (e n) k := by
  filter_upwards [h.compactD hL hK hε] with n hn N hN k hk
  have hp := hL.trans_le hk.1
  obtain ⟨P,ho,he⟩ := hN.waves k hp
  obtain ⟨w,hw⟩ := hN.reflect_wave k
  have hD := exteriorSpectrum_physical (e n)
  obtain ⟨_,Q,_,hi,_⟩ := hD k hp
  rw [he,hD.eq_wave hN.speed (horizonScale_pos (e n)) hp ho hi hN.start]
  exact hn k hk P Q w ho hi hw

end HawkingRadiation.TinyWall
