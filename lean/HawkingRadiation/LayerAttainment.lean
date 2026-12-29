import HawkingRadiation.LayerRates
import HawkingRadiation.Optimum

/-! # The attainable geometric minimum

The scalar geometric cost attains its minimum among limits of smooth
exteriors. This is a geometric statement. A scattering argument is needed
to identify the cost as the low-temperature luminosity slope.
-/

noncomputable section

open Set Real Filter
open scoped Topology ContDiff

namespace HawkingRadiation.Layer
open Support

/-- Smoothness across the matching surfaces and up to the horizon. -/
def Smooth (e : Exterior) : Prop :=
  ContDiffOn ℝ ∞ e.f (Ioi 0) ∧ ContDiffOn ℝ ∞ e.A (Ioi 0) ∧
  ContDiffOn ℝ ∞ e.E (Ioi 0) ∧ ContDiffOn ℝ ∞ e.P (Ioi 0) ∧
  ContDiffOn ℝ ∞ e.S (Ioi 0)

variable {l δ : ℝ} {ι : Type} [Paths ι] {i : ι}

theorem exterior_smooth (hi : i ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : Smooth (exterior hi hδ) := by
  obtain ⟨hf,ha,hq,he⟩ := fields_smooth hi hδ
  exact ⟨hf,ha.contDiffOn,he,hq.neg.div_const 2,he⟩

theorem family_smooth (hi : i ∈ Paths.domain) (δ : ℝ) : Smooth (family hi δ) := by
  unfold family
  split <;> exact exterior_smooth _ _

/-- The family contains a member at every sufficiently small positive
temperature, with uniform quadratic bounds in that temperature. -/
theorem prescribed_temperature (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ∃ b k : ℝ, 0 < b ∧ 0 ≤ k ∧ ∀ t ∈ Ioc (0:ℝ) b,
      ∃ (e : Exterior) (δ μ : ℝ), Smooth e ∧ e.τ = t ∧ δ ∈ Ioc (0:ℝ) (1/4) ∧
      (∀ r ∈ Icc (1:ℝ) 3, e.f r = RN δ r ∧ e.A r = e.A 1 ∧ e.Q r = (1-δ)/r^2) ∧
      (∀ r ≥ 6, e.f r = 1 - μ/r ∧ e.A r = 1 ∧ e.E r = 0 ∧ e.P r = 0 ∧ e.S r = 0) ∧
      |e.A 1 - core l| ≤ k*t^2 ∧ |μ - mass l*(1-t/(2*core l))| ≤ k*t^2 := by
  obtain ⟨b,hb,hs⟩ := family_small_temps hl
  obtain ⟨k,hk,hrate⟩ := temperature_rates hl
  refine ⟨b,k,hb,hk,?_⟩
  intro t ht
  obtain ⟨δ,hδ,he⟩ := hs t ht
  have hh := hrate δ hδ
  dsimp only at hh
  rw [he, family_eq hl hδ, exterior_mass hl hδ (le_refl 6)] at hh
  rw [family_eq hl hδ] at he
  refine ⟨exterior hl hδ, δ, B l δ 1, exterior_smooth hl hδ, he, hδ, ?_, ?_,
    hh.1, hh.2⟩
  · intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr.1
    obtain ⟨hf,ha,hq,_⟩ := core_region hl hδ hr0 hr.2
    refine ⟨hf, ha.trans (core_region hl hδ zero_lt_one (by norm_num)).2.1.symm, ?_⟩
    change -2 * (-Qr l δ r / 2) = _
    rw [hq]
    ring
  · intro r hr
    obtain ⟨hf,ha,hq,hu⟩ := vacuum_region hl hδ hr
    have hE : Er l δ r = 0 := by simp [Er, density, hq, hu]
    exact ⟨hf,ha,hE, by change -Qr l δ r/2 = _; simp [hq], hE⟩

/-- A set of limiting geometric data defined directly by smooth exteriors,
with no external assumption that the calibration constraints are sufficient. -/
def smoothPairs : Set (ℝ × ℝ) :=
  {z | ∃ e : ℝ → Exterior, (∀ d, Smooth (e d)) ∧ ColdLimit e (𝓝[>] (0:ℝ)) z.2 z.1}

theorem curve_attained (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    (mass l, core l) ∈ smoothPairs :=
  ⟨family hl, family_smooth hl, attained hl⟩

theorem optimal_attained : (muStar, AStar) ∈ smoothPairs := curve_attained lStar_mem

theorem smooth_minimum :
    IsLeast ((fun z : ℝ × ℝ => Spectrum.powerSlope z.1 z.2) '' smoothPairs) sigmaStar := by
  constructor
  · exact ⟨(muStar,AStar), optimal_attained, slope_eq_cost muStar AStar⟩
  rintro _ ⟨⟨μ,a⟩, ⟨e, _, he⟩, rfl⟩
  exact optimal_pair.2 ⟨(μ,a), he.admissible, rfl⟩

end HawkingRadiation.Layer
