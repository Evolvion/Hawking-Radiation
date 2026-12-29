import HawkingRadiation.ReferenceWaveInnerPoint

/-! # The uniform logarithmic expansion of the physical spherical power

For a charged core and a Schwarzschild end, with only a lapse floor
and mass bound between, the actual temperature, lapse, mass and
harmonic shift determine the first two corrections up to a uniform
quadratic error. In the proof the two logarithms arise from separate
real energy identities.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer Throat HawkingRadiation.Uniform

variable {e : Exterior} {k t α δ μ : ℝ} {D N : ℝ → ℝ}

namespace Inner

def integratedError (α : ℝ) :=
  ∫ k in Ioi 0, (smallC α k + largeC α k) * weight k

theorem cost (h : Profile e t α δ μ) (ht : t ≤ α) (ha : t*12 ≤ 1)
    (hD : FinitePower D) (hN : FinitePower N)
    (hw : ∀ k, 0 < k → Nonempty (AtCut e t k (D k) (N k)) ∧
        Nonempty (WallSolution (t*μ) (t*12) k (N k))) :
    |luminosity D - luminosity N - t*((12*π-2*Support.seriesMoment)/e.A 1) -
      2*Finite.bMinus (e.A 1) (shift e t δ)*t^2*log (1/t)*Spectrum.meanSquare| ≤
      integratedError α * t^2 := by
  let c := 2*Finite.bMinus (e.A 1) (shift e t δ)*t^2*log (1/t)
  let F (k : ℝ) := D k*weight k-N k*weight k - t*(loss k/e.A 1*weight k) -
    c*(k^2*weight k)
  have hl : IntegrableOn (fun k => loss k/e.A 1*weight k) (Ioi 0) := by
    simp_rw [div_mul_eq_mul_div]
    exact loss_weight_integrable.div_const _
  have he : (∫ k in Ioi 0, F k) =
      luminosity D - luminosity N - t*((12*π-2*Support.seriesMoment)/e.A 1) -
      c*Spectrum.meanSquare := by
    unfold F
    erw [integral_sub ((Integrable.sub hD hN).sub (hl.const_mul t))
      ((weight_moment 2).const_mul c),integral_sub (Integrable.sub hD hN) (hl.const_mul t),
      integral_sub hD hN,integral_const_mul,integral_const_mul,weighted_loss,weight_second,
      luminosity_integral,luminosity_integral]
  rw [← he,← Real.norm_eq_abs,integratedError,← integral_mul_const]
  apply norm_integral_le_of_norm_le ((tame α).integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  obtain ⟨⟨w⟩,⟨v⟩⟩ := hw k hk
  have hm := (mul_pos h.time h.mass_pos).le
  have hn : N k ∈ Ioc (0:ℝ) 2 := by
    rw [← v.density]
    exact ⟨v.outgoing.N_pos hm hk h.outside,
      Schwarzschild.density_le_two v.reflecting v.outgoing hm h.outside h.gap hk⟩
  have hu := pointwise w h hk ht hn v ha
  have hf : F k = (D k-N k -t*(loss k/e.A 1) -
      drift (e.A 1) (shift e t δ) k * t^2 * log (1/t))*weight k := by
    unfold F c drift
    ring
  rw [hf,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk),mul_right_comm _ (weight k)]
  exact mul_le_mul_of_nonneg_right hu (weight_pos hk).le

end Inner

def logError (α : ℝ) :=
  Inner.integratedError α + 144*Outer.integratedError +
    11/3*Spectrum.meanSquare*4*log 12

theorem logarithm (h : Profile e t α δ μ) (ht : t ≤ α) (ha : t*12 ≤ 1)
    (hD : PhysicalSpectrum (thermal e t) t D) :
    |luminosity D - 1 - Spectrum.powerSlope μ (e.A 1)*e.τ -
      Finite.kappa μ (e.A 1) (shift e t δ) 0 * e.τ^2 * log (1/t)| ≤ logError α * t^2 := by
  obtain ⟨N,hn,hw⟩ := h.problems hD
  have hm := (mul_pos h.time h.mass_pos).le
  have hi : FinitePower N := by
    refine Integrable.mono' (weight_integrable.const_mul 2)
      (hn.mul weight_integrable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    obtain ⟨v⟩ := (hw k hk).2
    rw [← v.density,Real.norm_eq_abs,abs_of_pos (mul_pos
      (v.outgoing.N_pos hm hk h.outside) (weight_pos hk))]
    exact mul_le_mul_of_nonneg_right
      (Schwarzschild.density_le_two v.reflecting v.outgoing hm h.outside h.gap hk)
      (weight_pos hk).le
  have hf := hD.integrable (thermal_speed _ h.time) h.time (thermal_envelope _ h.time)
  have hu := Inner.cost h ht ha hf hi hw
  have hv := Outer.integrated hi hm h.gap h.outside ha (fun _ hk => (hw _ hk).2)
  have he : log (1/(t*12)) = log (1/t) - log 12 := by
    rw [← div_div,log_div (one_div_pos.mpr h.time).ne' (by norm_num)]
  rw [he] at hv
  have hx : |11/3*Spectrum.meanSquare*μ^2*t^2*log 12| ≤
      11/3*Spectrum.meanSquare*4*log 12*t^2 := by
    have hg : 0 ≤ Spectrum.meanSquare := by rw [planck_mean_square]; positivity
    have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 12)
    rw [abs_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ h.mass.1 h.mass.2 2
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 11/3*Spectrum.meanSquare*t^2*log 12 by positivity)]
  have hs : Spectrum.powerSlope μ (e.A 1)*e.τ =
      Support.seriesMoment*(t*μ)+t*((12*π-2*Support.seriesMoment)/e.A 1) := by
    rw [slope_eq_cost,cost,h.scale]
    field_simp
  have hk : Finite.kappa μ (e.A 1) (shift e t δ) 0 * e.τ^2 =
      11/3*Spectrum.meanSquare*(t*μ)^2 +
      2*Finite.bMinus (e.A 1) (shift e t δ)*t^2*Spectrum.meanSquare := by
    rw [h.scale,Finite.kappa,Finite.bPlus,planck_mean_square]
    ring
  rw [hs,hk,logError,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

end HawkingRadiation.ReferenceWave
