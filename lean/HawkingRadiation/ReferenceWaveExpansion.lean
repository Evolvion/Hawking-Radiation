import HawkingRadiation.ReferenceWaveFinite

/-! # The finite reference expansion from physical scattering

The constant here uses regularized real-space integrals. Its
definition involves no limiting spectra and no choice of exterior
sequence. The Planck integral is absolutely convergent.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open HawkingRadiation.Uniform

namespace ReferenceWave

def thermalResponse := response muStar AStar bStar limitSpeed

def finiteStar := luminosity thermalResponse/(4*π)^2 +
  (-(Support.seriesMoment*muStar/(2*AStar))/(4*π) + kappaStar bStar*log (4*π))

def movingPart (δ : ℝ → ℝ) (τ : ℝ) :=
  (luminosity (exteriorSpectrum (reference τ))-1-
    Spectrum.powerSlope (mass τ) (lapse τ)*τ -
    Finite.kappa (mass τ) (lapse τ) (shift (reference τ) (scale τ) (δ τ)) 0*
      τ^2*log (1/scale τ))/scale τ^2

def movingResponse (δ : ℝ → ℝ) (τ k : ℝ) :=
  remainder (exteriorSpectrum (reference τ)) (scale τ) (mass τ) (lapse τ)
    (shift (reference τ) (scale τ) (δ τ)) k

variable {δ : ℝ → ℝ}
  (h : ∀ᶠ τ in 𝓝[>] (0:ℝ), Profile (reference τ) (scale τ) (AStar/2) (δ τ) (mass τ))
include h

theorem finite_sequence {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝[>] 0)) :
    FinitePower thermalResponse ∧
    Tendsto (movingPart δ ∘ τ) atTop (𝓝 (luminosity thermalResponse)) ∧
    ∀ k, 0 < k → Tendsto (fun n => movingResponse δ (τ n) k) atTop (𝓝 (thermalResponse k)) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually (h.and reference_temperature))
  let θ (n : ℕ) := τ (n+j)
  let e (n : ℕ) := reference (θ n)
  have he (n : ℕ) : (e n).τ = θ n := (hj _ (Nat.le_add_left _ _)).2
  have hp (n : ℕ) : Profile (e n) (scale (θ n)) (AStar/2) (δ (θ n)) (mass (θ n)) :=
    (hj _ (Nat.le_add_left _ _)).1
  have hx : Tendsto θ atTop (𝓝[>] 0) := ht.comp (tendsto_add_atTop_nat j)
  have hc : Tendsto (fun n => scale (θ n)) atTop (𝓝 0) := by
    have hu := (tendsto_nhdsWithin_iff.mp hx).1.div_const (4*π)
    rw [zero_div] at hu
    apply hu.congr'
    filter_upwards with n
    exact congrArg (·/(4*π)) (he n).symm
  have hs : Tendsto (fun n => start (δ (θ n))/scale (θ n)) atTop (𝓝 (1/AStar)) := by
    have hh := (lead_limit.sub (shift_limit h)).comp hx
    rw [bStar,sub_sub_cancel] at hh
    apply hh.congr'
    filter_upwards with n
    simp only [Function.comp_apply,shift,sub_sub_cancel,scale]
  have hh := finite_limit (e := e) (t := fun n => scale (θ n)) (μ := fun n => mass (θ n))
    (δ := fun n => δ (θ n)) hp (fun n => exteriorSpectrum_physical (e n))
    hc (frozen_mass.tends.comp hx) (frozen_lapse.tends.comp hx) ((shift_limit h).comp hx) hs
    (fun _ hr => (speed_limit hr).comp hx) ((travel_limit (by norm_num : (2:ℝ) ≤ 12)).comp hx)
  refine ⟨hh.1,?_,fun k hk => (tendsto_add_atTop_iff_nat j).mp (hh.2.2 k hk)⟩
  apply (tendsto_add_atTop_iff_nat j).mp
  apply hh.2.1.congr'
  filter_upwards with n
  rw [he]
  rfl

theorem moving_limit :
    Tendsto (movingPart δ) (𝓝[>] (0:ℝ)) (𝓝 (luminosity thermalResponse)) :=
  tendsto_iff_seq_tendsto.mpr fun _ ht => (finite_sequence h ht).2.1

theorem response_limit {k : ℝ} (hk : 0 < k) :
    Tendsto (fun τ => movingResponse δ τ k) (𝓝[>] (0:ℝ)) (𝓝 (thermalResponse k)) :=
  tendsto_iff_seq_tendsto.mpr fun _ ht => (finite_sequence h ht).2.2 k hk

omit h in
theorem response_integrable : FinitePower thermalResponse := by
  obtain ⟨_,hd⟩ := profile
  obtain ⟨_,ht⟩ := exists_seq_tendsto (𝓝[>] (0:ℝ))
  exact (finite_sequence hd ht).1

omit h in
theorem conversion :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), 0 < τ ∧ scale τ = τ/(4*π) ∧
      log (1/scale τ) = log (1/τ)+log (4*π) := by
  filter_upwards [reference_temperature,self_mem_nhdsWithin] with τ he hτ
  have hp : 0 < τ := hτ
  have hs : scale τ = τ/(4*π) := by rw [scale,horizonScale,he]
  refine ⟨hp,hs,?_⟩
  rw [hs,div_div_eq_mul_div,← div_mul_eq_mul_div,log_mul (by positivity) (by positivity)]

end ReferenceWave

open ReferenceWave

/-- Full quadratic expansion in prescribed temperature. The explicit
constant uses the two regularized radial integrals and the finite
travel through the intervening geometry. -/
theorem reference_spherical_expansion :
    Expansion (fun τ => luminosity (exteriorSpectrum (reference τ)))
      sigmaStar (kappaStar bStar) finiteStar := by
  obtain ⟨δ,hd⟩ := profile
  apply (((moving_limit hd).div_const ((4*π)^2)).add (freeze_cost hd)).congr'
  filter_upwards [conversion] with τ hτ
  obtain ⟨hp,hs,hl⟩ := hτ
  rw [movingPart,hl,hs,quadraticPart]
  field_simp
  ring

end HawkingRadiation
