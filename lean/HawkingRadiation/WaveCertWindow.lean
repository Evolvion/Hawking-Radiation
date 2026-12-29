import HawkingRadiation.WaveCertWindowCost

/-! # Replacing each compact comparison window by the bin endpoints -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer HawkingRadiation.Uniform

open FiniteLayer

variable {e : Exterior} {b : ThermalWindow} {w : ℝ}

theorem strip_remainder (he : 0.056 ≤ e.τ)
    (h : ColdSpeed (thermal e (horizonScale e)) (horizonScale e))
    (hl : b.low ≤ windowLow) (hh : 1 ≤ b.high)
    (hw : w / horizonScale e - b.high ∈ Icc (0:ℝ) (1/10^14)) :
    b.middle (exteriorSpectrum e) - strip e (windowLow/horizonScale e) (w/horizonScale e) ∈
      Icc (-(4/10^11):ℝ) (2/10^11) := by
  have hm := cutoff_bounds he
  have h₁ := hl.trans hm.1
  have h₂ := hm.2.trans ((by norm_num : (1:ℝ)/8000 ≤ 1).trans hh)
  have h₃ := sub_nonneg.mp hw.1
  have h₄ := b.pos.le.trans b.lt.le
  have h₅ := low_strip he h b.pos.le hl
  have h₆ := high_strip he h₄ hw
  have h₇ : b.middle (exteriorSpectrum e) = strip e b.low b.high := by
    rw [ThermalWindow.middle,strip,integral_Icc_eq_integral_Ioc]
  rw [h₇,strip_join e b.pos.le h₁ h₂,strip_join e (b.pos.le.trans h₁) h₂ h₃]
  constructor <;> linarith only [h₅.1,h₅.2,h₆.1,h₆.2]

theorem shifted_difference (he : 0.056 ≤ e.τ)
    (h : ColdSpeed (thermal e (horizonScale e)) (horizonScale e))
    (hl : b.low ≤ windowLow) (hh : 1 ≤ b.high)
    (hw : w / horizonScale e - b.high ∈ Icc (0:ℝ) (1/10^14)) :
    |b.difference e -
      ((∫ k in Ioc ((1/2^21)/horizonScale e) (w/horizonScale e), exteriorSpectrum e k * weight k) -
       (∫ k in Ioc ((1/2^21)/horizonScale e) (w/horizonScale e), Charged.spectrum e.τ k * weight k))|
      ≤ 1/10^10 := by
  have hτ := Charged.temperature e.temperature
  have ht : horizonScale (Charged.exterior e.τ) = horizonScale e := by
    rw [horizonScale,hτ,horizonScale]
  have hc := ProfileCert.cold_charged (horizonScale_pos (Charged.exterior e.τ)) e.temperature
  have hu := strip_remainder he h hl hh hw
  have hv := strip_remainder (e := Charged.exterior e.τ) (w := w)
    (by rwa [hτ]) hc hl hh (by rwa [ht])
  rw [ht] at hv
  unfold strip windowLow at hu hv
  unfold ThermalWindow.difference Charged.spectrum
  exact abs_le.mpr ⟨by linarith only [hu.1,hv.2],by linarith only [hu.2,hv.1]⟩


theorem hot_window
    (hw : w / horizonScale inside - 32 ∈ Icc (0:ℝ) (1/10^14)) :
    |NearHorizon.waveWindow.difference inside -
      ((∫ k in Ioc ((1/2^21)/horizonScale inside) (w/horizonScale inside),
          exteriorSpectrum inside k * weight k) -
       (∫ k in Ioc ((1/2^21)/horizonScale inside) (w/horizonScale inside),
          Charged.spectrum inside.τ k * weight k))| ≤ 1/10^10 := by
  apply shifted_difference _ (ProfileCert.cold_inside (horizonScale_pos _)) _ _ hw
  · rw [inside_physical.2.2]
    norm_num
  · norm_num [NearHorizon.waveWindow,NearHorizon.bandCutoff,windowLow]
  norm_num [NearHorizon.waveWindow]

theorem outer_window {L τ : ℝ} (hL : L ∈ Icc (0:ℝ) 0.002)
    (hτ : τ ∈ Icc (0.056:ℝ) 0.0568)
    (hw : w / horizonScale (outerModel L τ) - 36 ∈ Icc (0:ℝ) (1/10^14)) :
    |coldWindow.difference (outerModel L τ) -
      ((∫ k in Ioc ((1/2^21)/horizonScale (outerModel L τ)) (w/horizonScale (outerModel L τ)),
          exteriorSpectrum (outerModel L τ) k * weight k) -
       (∫ k in Ioc ((1/2^21)/horizonScale (outerModel L τ)) (w/horizonScale (outerModel L τ)),
          Charged.spectrum (outerModel L τ).τ k * weight k))| ≤ 1/10^10 := by
  apply shifted_difference _ (ProfileCert.cold_outer (horizonScale_pos _) hL hτ) _ _ hw
  · rw [(outer_physical hL hτ).2.2]
    exact hτ.1
  · norm_num [coldWindow,windowLow]
  norm_num [coldWindow]

end HawkingRadiation.WaveCert
