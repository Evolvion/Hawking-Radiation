import HawkingRadiation.ImpedanceDiagonal

/-! Construction of the radiation data from the exterior and its
physical frequency spectrum. Both half-line spectral identities and
the interior diagonal bound follow from the spherical wave equations. -/
noncomputable section
namespace HawkingRadiation

open MeasureTheory Set Real Filter Transfer HawkingRadiation.Uniform.Weyl
open scoped Topology

variable {e : Exterior} {t B ρ : ℝ} {D N Ns : ℝ → ℝ}

theorem CutData.actualSpectrum (h : CutData e t B ρ D N Ns) (hc : Cut e t B ρ) :
    SpectrumData (thermal e t) t (t*ρ) N := by
  refine ⟨thermal_speed e hc.scale,hc.above,?_⟩
  intro k hk
  obtain ⟨P,_,_,ho,_,_,_,he⟩ := h.waves k hk
  exact ⟨P,ho,he⟩

theorem CutData.modelSpectrum (h : CutData e t B ρ D N Ns) (hc : Cut e t B ρ) :
    SpectrumData (schwarzschild (t*e.Mg ρ)) (t*e.Mg ρ) (t*ρ) Ns := by
  refine ⟨Schwarzschild.speed hc.pos.le,by linarith [hc.gap,hc.pos],?_⟩
  intro k hk
  obtain ⟨s⟩ := h.solutions k hk
  exact ⟨s.ψ,s.outgoing,s.density.symm⟩

namespace Uniform

theorem PhysicalSpectrum.cut_data (h : PhysicalSpectrum (thermal e t) t D) (hc : Cut e t B ρ) :
    ∃ N Ns, CutData e t B ρ D N Ns := by
  obtain ⟨N,hn⟩ := has_spectrum (thermal_speed e hc.scale) hc.above
  have hm : t*e.Mg ρ < t*ρ := by linarith [hc.gap,hc.pos]
  obtain ⟨Ns,hs⟩ := has_spectrum (Schwarzschild.speed hc.pos.le) hm
  refine ⟨N,Ns,?_,hn.finite,?_,hs.measurable,hn.diagonal hc.before,
    hn.represents,hs.represents⟩
  · intro k hk
    obtain ⟨P,ho,he⟩ := hn.waves k hk
    obtain ⟨Q,hi⟩ := exists_incoming hn.speed hc.scale k
    obtain ⟨w,hw⟩ := hn.reflect_wave k
    exact ⟨P,Q,w,ho,hi,hw,h.eq_wave hn.speed hc.scale hk ho hi hc.above,he⟩
  · intro k hk
    obtain ⟨P,ho,he⟩ := hs.waves k hk
    obtain ⟨w,hw⟩ := hs.reflect_wave k
    exact ⟨⟨w,P,hw,ho,he.symm⟩⟩

/-- Any frequency-by-frequency choice of physical free-end waves works. -/
theorem PhysicalSpectrum.radiation (h : PhysicalSpectrum (thermal e t) t D)
    (hs : e.τ = 4*π*t) : Radiation e t D := by
  have ht := e.temperature.1
  rw [hs] at ht
  have hp := pos_of_mul_pos_right ht (by positivity)
  exact ⟨hs,h.integrable (thermal_speed e hp) hp (thermal_envelope e hp),
    fun _ _ hc => h.cut_data hc⟩

/-- The canonical spectrum with no additional scattering hypotheses. -/
theorem exteriorRadiation (e : Exterior) :
    Radiation e (horizonScale e) (exteriorSpectrum e) :=
  (exteriorSpectrum_physical e).radiation (by unfold horizonScale; field_simp)

end Uniform
end HawkingRadiation
