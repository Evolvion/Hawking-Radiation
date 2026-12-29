import HawkingRadiation.WaveCertPropagate

/-! # End-to-end physical determinant for a checked bin -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack HawkingRadiation.Uniform

variable {s : Site} {r : Route} {e : Exterior} {k x : ℝ} {c u : State}

/-- The exact waves can carry independent unit phases. A successful
route certifies their physical determinant modulus at every real
frequency in the bin with a single absolute error. -/
theorem evaluate_pos (he : s.Valid e) (hw : horizonScale e*k = r.f.freq x)
    (hk : 0 < k) (hx : |x| ≤ 1) (h : r.check s) (hRun : r.Run s c u) :
    ∃ (C U : Vec) (M : ℝ), c.Valid r.n x C ∧ u.Valid r.n x U ∧ 0 < M ∧
      exteriorSpectrum e k = 1/M^2 ∧ |M-‖dot C U‖| ≤ 1/10^11 := by
  obtain ⟨_,hs,hf,hr,hl,htail⟩ := hRun
  have ht := horizonScale_pos e
  have hv := thermal_speed e ht
  have hp := exteriorSpectrum_physical e
  obtain ⟨P,Q,ho,hi,_⟩ := hp k hk
  have hb := Route.bounds h hx (hw ▸ mul_pos ht hk) he.temp_pos he.wall
  obtain ⟨V,hV,hv'⟩ := he.core_transfer hw ht hx hb hi hs hr
  obtain ⟨U,hU,hu⟩ := he.layer_transfer hw ht hx hb hi hV hv' hl
  obtain ⟨C,hC,hc⟩ := he.tail_transfer hw ht hk hx hb ho hf htail
  have hm := radius ht he.wall
  have hW := ho.W_pos hi ht hk hm
  rw [Complex.normSq_eq_norm_sq] at hW
  refine ⟨C,U,‖P.W Q (horizonScale e*s.hi)‖,hC,hU,?_,?_,?_⟩
  · exact lt_of_le_of_ne (norm_nonneg _) (by intro h₀; rw [← h₀] at hW; norm_num at hW)
  · rw [hp.eq_wave hv ht hk ho hi hm,P.D_eq Q ht hk,Complex.normSq_eq_norm_sq]
  exact hb.determinant ht hk he.wall hw hv ho hi hc hu

theorem evaluate (he : s.Valid e) (hw : horizonScale e*k = r.f.freq x)
    (hk : 0 < k) (hx : |x| ≤ 1) (h : r.check s) (hRun : r.Run s c u) :
    ∃ (C U : Vec) (M : ℝ), c.Valid r.n x C ∧ u.Valid r.n x U ∧ 0 ≤ M ∧
      exteriorSpectrum e k = 1/M^2 ∧ |M-‖dot C U‖| ≤ 1/10^11 := by
  obtain ⟨C,U,M,hC,hU,hM,heq,hm⟩ := evaluate_pos he hw hk hx h hRun
  exact ⟨C,U,M,hC,hU,hM.le,heq,hm⟩

theorem charged_evaluate (he : s.Valid e) (hw : horizonScale e*k = r.f.freq x)
    (hk : 0 < k) (hx : |x| ≤ 1) (h : r.check s.rn) (hRun : r.Run s.rn c u) :
    ∃ (C U : Vec) (M : ℝ), c.Valid r.n x C ∧ u.Valid r.n x U ∧ 0 ≤ M ∧
      Charged.spectrum e.τ k = 1/M^2 ∧ |M-‖dot C U‖| ≤ 1/10^11 := by
  have hω : horizonScale (Charged.exterior e.τ)*k = r.f.freq x := by
    rw [horizonScale,Charged.temperature e.temperature]
    exact hw
  exact evaluate he.rn hω hk hx h hRun

end HawkingRadiation.WaveCert
