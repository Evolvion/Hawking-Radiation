import HawkingRadiation.ReferenceWaveSeparate

/-! # Evaluation of the full thermal response

First average the uncollected real-space formula. The two regularized
ends then give the finite spectral coefficient, including the linear
change of exterior mass. Its average is the closed coefficient γ.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave
open Transfer Throat

theorem luminosity_spectralPart : luminosity spectralPart = finiteStar := by
  let c := π*(-(muStar/(2*AStar)))/(4*π)
  let d := kappaStar bStar*log (4*π)/Spectrum.meanSquare
  have he (k : ℝ) : spectralPart k*weight k =
      thermalResponse k*weight k/(4*π)^2+c*(k*weight k)+d*(k^2*weight k) := by
    unfold spectralPart spectralLog c d
    ring
  have hi := Integrable.div_const response_integrable ((4*π)^2)
  have hj : IntegrableOn (fun k => k*weight k) (Ioi 0) := by simpa using weight_moment 1
  rw [luminosity_integral]
  simp_rw [he]
  erw [integral_add (hi.add (hj.const_mul c)) ((weight_moment 2).const_mul d),
    integral_add hi (hj.const_mul c),integral_div,integral_const_mul,
    integral_const_mul,weight_first,weight_second,finiteStar,luminosity_integral,moment_eq]
  have hp := Spectrum.meanSquare_pos
  unfold c d
  field_simp
  ring

/-- Finite coefficient at fixed frequency after the temperature conversion.
The second term is the drift of the exterior mass. -/
def closedPart (m A b M k : ℝ) :=
  Finite.response m A b M (k/(2*π))/4 - m/(8*A)*k

theorem mean_closedPart (m A b M : ℝ) :
    luminosity (closedPart m A b M) = Finite.gamma m A b 0 M Finite.meanA Finite.dZero := by
  have he (k : ℝ) : closedPart m A b M k*weight k =
      Finite.response m A b M (k/(2*π))*weight k/4 - m/(8*A)*(k*weight k) := by
    unfold closedPart
    ring
  have hi := Finite.planck_response_integrable m A b M
  have hj : IntegrableOn (fun k => k*weight k) (Ioi 0) := by simpa using weight_moment 1
  rw [luminosity_integral]
  simp_rw [he]
  rw [integral_sub (hi.div_const 4) (hj.const_mul _),integral_div,integral_const_mul,
    Finite.planck_response,weight_first]
  have hm : Spectrum.mean = 2*π*Finite.meanA := by
    rw [planck_mean,Finite.meanA,show Finite.zetaFive = Support.zetaFive by rfl]
    field_simp
    ring
  rw [hm]
  ring

theorem spectralPart_of_joint {M k : ℝ} (hk : 0 < k)
    (hm : geometric muStar AStar bStar limitSpeed = joint muStar AStar M) :
    spectralPart k = closedPart muStar AStar bStar M k := by
  have he : spectralLog k = logTerm muStar AStar bStar/(4*π)^2*k^2 := by
    rw [← coefficient,spectralLog,kappaStar]
    ring
  rw [spectralPart,he,thermalResponse,closedPart,
    show response muStar AStar bStar limitSpeed k = _ from
      eq_sub_of_add_eq (collect AStar_pos hk hm)]
  field_simp
  ring

theorem finiteStar_of_joint {M : ℝ}
    (hm : geometric muStar AStar bStar limitSpeed = joint muStar AStar M) :
    finiteStar = gammaStar bStar M := by
  rw [← luminosity_spectralPart,gammaStar,← mean_closedPart,luminosity_integral,luminosity_integral]
  apply setIntegral_congr_fun measurableSet_Ioi
  exact fun _ hk => congrArg (·*_) (spectralPart_of_joint hk hm)

end HawkingRadiation.ReferenceWave
