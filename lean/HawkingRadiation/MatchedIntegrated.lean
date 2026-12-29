import HawkingRadiation.MatchedControl

/-! # Thermal integral of the replacement cost at the moving cut -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

def integratedError (b σ : ℝ) (C : ℝ → ℝ) :=
  ∫ k in Ioi 0, responseBound b σ C k * weight k

def logError (b σ : ℝ) (C : ℝ → ℝ) :=
  integratedError b σ C + (cut b)^2*Outer.integratedError +
    11/3*Spectrum.meanSquare*b^2*log (cut b)

namespace Control

variable {σ : ℝ} {C : ℝ → ℝ} (g : Control e t b δ σ C)
    (h : Profile e α β b δ μ) (hs : e.τ = 4*π*t) (ha : t*cut b ≤ 1)
include g h hs ha

theorem cost {D N : ℝ → ℝ}
    (hD : FinitePower D) (hN : FinitePower N)
    (hw : ∀ k, 0 < k → Nonempty (Row e t b k (D k) (N k)) ∧
        Nonempty (WallSolution (t*μ) (t*cut b) k (N k))) :
    |luminosity D - luminosity N - t*((12*π-2*Support.seriesMoment)/e.A 1) -
      2*Finite.bMinus (e.A 1) (shift e t δ)*t^2*log (1/t)*Spectrum.meanSquare| ≤
      integratedError b σ C * t^2 := by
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
  apply norm_integral_le_of_norm_le ((tame_response (σ := σ) (b := b) g.tame).integrable.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  obtain ⟨⟨w⟩,⟨v⟩⟩ := hw k hk
  have hu := g.pointwise h hs ha hk w v
  have hf : F k = (D k-N k -t*(loss k/e.A 1) -
      Inner.drift (e.A 1) (shift e t δ) k * t^2 * log (1/t))*weight k := by
    unfold F c Inner.drift
    ring
  rw [hf,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos hk),mul_right_comm _ (weight k)]
  exact mul_le_mul_of_nonneg_right hu (weight_pos hk).le

theorem logarithm {D : ℝ → ℝ}
    (hD : PhysicalSpectrum (thermal e t) t D) :
    |luminosity D - 1 - Spectrum.powerSlope μ (e.A 1)*e.τ -
      Finite.kappa μ (e.A 1) (shift e t δ) 0 * e.τ^2 * log (1/t)| ≤ logError b σ C * t^2 := by
  obtain ⟨N,hn,hw⟩ := h.problems hs hD
  have ht := h.time hs
  have hm := (mul_pos (h.time hs) h.mass_pos).le
  have hi : FinitePower N := by
    refine Integrable.mono' (weight_integrable.const_mul 2)
      (hn.mul weight_integrable.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    obtain ⟨v⟩ := (hw k hk).2
    rw [← v.density,Real.norm_eq_abs,abs_of_pos (mul_pos
      (v.outgoing.N_pos hm hk (h.outside hs)) (weight_pos hk))]
    exact mul_le_mul_of_nonneg_right
      (Schwarzschild.density_le_two v.reflecting v.outgoing hm (h.outside hs) (h.gap hs) hk)
      (weight_pos hk).le
  have hf := hD.integrable (thermal_speed _ (h.time hs)) (h.time hs) (thermal_envelope _ (h.time hs))
  have hu := g.cost h hs ha hf hi hw
  have hv := Outer.integrated hi hm (h.gap hs) (h.outside hs) ha (fun _ hk => (hw _ hk).2)
  have he : log (1/(t*cut b)) = log (1/t) - log (cut b) := by
    rw [← div_div,log_div (one_div_pos.mpr (h.time hs)).ne' h.cut_pos.ne']
  rw [he] at hv
  have hx : |11/3*Spectrum.meanSquare*μ^2*t^2*log (cut b)| ≤
      11/3*Spectrum.meanSquare*b^2*log (cut b)*t^2 := by
    have hg : 0 ≤ Spectrum.meanSquare := by rw [planck_mean_square]; positivity
    have hl := log_nonneg (by linarith [h.cut_ge] : (1:ℝ) ≤ cut b)
    rw [abs_of_nonneg (by positivity)]
    have hh := pow_le_pow_left₀ h.mass_pos.le h.mass_lt.le 2
    linarith only [mul_le_mul_of_nonneg_left hh
      (show 0 ≤ 11/3*Spectrum.meanSquare*t^2*log (cut b) by positivity)]
  have hσ : Spectrum.powerSlope μ (e.A 1)*e.τ =
      Support.seriesMoment*(t*μ)+t*((12*π-2*Support.seriesMoment)/e.A 1) := by
    rw [slope_eq_cost,HawkingRadiation.cost,hs]
    field_simp
  have hk : Finite.kappa μ (e.A 1) (shift e t δ) 0 * e.τ^2 =
      11/3*Spectrum.meanSquare*(t*μ)^2 +
      2*Finite.bMinus (e.A 1) (shift e t δ)*t^2*Spectrum.meanSquare := by
    rw [hs,Finite.kappa,Finite.bPlus,planck_mean_square]
    ring
  rw [hσ,hk,logError,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hx).1,(abs_le.mp hx).2]

end Control

end HawkingRadiation.Matched
