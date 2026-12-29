import HawkingRadiation.Thermodynamics
import HawkingRadiation.BandBounds

/-! # The optimising slope and its spectral consequences

The scalar stationarity equation has exactly one solution in the
specified interval. These statements use the infinite Planck integrals
and the actual supporting curve. They require no supplied decimal bounds.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support

def lStar : ℝ := lambdaStar seriesMoment
def AStar : ℝ := core lStar
def muStar : ℝ := mass lStar
def sigmaStar : ℝ := cost seriesMoment muStar AStar / (4 * π)

theorem moment_lower : 12 ≤ seriesMoment := by linarith [seriesMoment_bounds.1]
theorem moment_pos : 0 < seriesMoment := by linarith [moment_lower]
theorem moment_upper : seriesMoment ≤ 241/20 := by linarith [seriesMoment_bounds.2]
theorem throat_pos : 0 < 12*π - 2*seriesMoment := by linarith [pi_gt_d4, moment_upper]
theorem lStar_mem : lStar ∈ Icc (59/100 : ℝ) (63/100) :=
  (lambdaStar_spec moment_lower moment_upper).1
theorem lStar_eq : slopeLHS seriesMoment lStar = 12 * π - 2 * seriesMoment :=
  (lambdaStar_spec moment_lower moment_upper).2
theorem AStar_pos : 0 < AStar := core_pos _
theorem AStar_lt_one : AStar < 1 := (core_bounds lStar_mem).2
theorem muStar_pos : 0 < muStar := mass_pos _
theorem muStar_lt_two : muStar < 2 := (mass_upper lStar_mem).trans (by norm_num)
theorem muStar_lt : muStar < 2/AStar :=
  muStar_lt_two.trans (by rw [lt_div_iff₀ AStar_pos]; linarith [AStar_lt_one])

theorem charged_slope : cost seriesMoment 2 1 / (4 * π) = 3 := by
  rw [div_eq_iff (by positivity : 4 * π ≠ 0), cost]
  ring

theorem sigmaStar_lt_three : sigmaStar < 3 := by
  rw [← charged_slope]
  exact div_lt_div_of_pos_right (below_charged lStar_mem moment_lower) (by positivity)

theorem sigmaStar_pos : 0 < sigmaStar :=
  div_pos (add_pos (mul_pos moment_pos muStar_pos) (div_pos throat_pos AStar_pos)) (by positivity)

/-- Closed formula in terms of just the supporting primitive K. -/
theorem sigmaStar_formula :
    sigmaStar = (1 + lStar) * (2 * seriesMoment * exp (-K lStar (1/4)) *
      ((12*π - 2*seriesMoment)/lStar) ^ lStar) ^ (1 / (1 + lStar)) / (4*π) := by
  rw [sigmaStar, muStar, AStar, cost_closed lStar_mem moment_pos lStar_eq]

/-- The selected pair satisfies the whole continuum of support bounds. -/
theorem candidate_admissible {l : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    0 ≤ slack l muStar AStar := by
  have ht := K_tangent lStar_mem hl (show (0:ℝ) ≤ 1/4 by norm_num)
  rw [slack, muStar, log_mass, AStar, core, log_exp]
  linarith

/-- All positive pairs obeying the geometric inequalities, with no restriction
to a particular matter model. -/
def admissiblePairs : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ 0 < z.2 ∧ ∀ l ∈ Icc (59/100 : ℝ) (63/100), 0 ≤ slack l z.1 z.2}

/-- Exact minimisation over all the supporting half-planes in logarithmic
coordinates. The construction of smooth material profiles is separate. -/
theorem optimal_pair :
    IsLeast ((fun z : ℝ × ℝ => Spectrum.powerSlope z.1 z.2) '' admissiblePairs) sigmaStar := by
  constructor
  · exact ⟨(muStar, AStar), ⟨muStar_pos, AStar_pos, fun _ => candidate_admissible⟩,
      slope_eq_cost muStar AStar⟩
  rintro _ ⟨⟨μ,A⟩, ⟨hm,ha,hs⟩, rfl⟩
  change sigmaStar ≤ Spectrum.powerSlope μ A
  rw [slope_eq_cost]
  exact div_le_div_of_nonneg_right
    (cost_min lStar_mem moment_pos lStar_eq hm ha (hs _ lStar_mem)) (by positivity)

variable {ι : Type*} {φ : Filter ι} [φ.NeBot] {e : ι → Exterior} {μ A : ℝ}

theorem ColdLimit.admissible (h : ColdLimit e φ A μ) : (μ, A) ∈ admissiblePairs :=
  ⟨zero_lt_one.trans_le h.mass_ge_one, h.positive, fun _ hl => sub_nonneg.mpr (h.log_support hl)⟩

theorem ColdLimit.minimum (h : ColdLimit e φ A μ) :
    sigmaStar ≤ cost seriesMoment μ A / (4*π) := by
  rw [← slope_eq_cost]
  exact optimal_pair.2 ⟨(μ,A), h.admissible, rfl⟩

theorem ColdLimit.equality (h : ColdLimit e φ A μ) :
    cost seriesMoment μ A / (4*π) = sigmaStar ↔ μ = muStar ∧ A = AStar := by
  rw [sigmaStar, div_left_inj' (by positivity : (4:ℝ)*π ≠ 0)]
  exact cost_eq_iff lStar_mem moment_pos lStar_eq h.admissible.1 h.positive
    (h.admissible.2.2 _ lStar_mem)

/-- A quantitative version of uniqueness. -/
theorem ColdLimit.stability (h : ColdLimit e φ A μ) :
    sigmaStar + seriesMoment * muStar * (slack lStar μ A +
      lStar ^ 2 * displacement lStar A ^ 2 / 4) / (4*π) ≤
      cost seriesMoment μ A / (4*π) := by
  rw [sigmaStar, ← add_div]
  exact div_le_div_of_nonneg_right (cost_stability lStar_mem moment_pos lStar_eq
    h.admissible.1 h.positive (h.admissible.2.2 _ lStar_mem)) (by positivity)

theorem every_frequency {k : ℝ} (hk : 0 < k) :
    0.011 * k < Spectrum.correction 2 1 k - Spectrum.correction muStar AStar k :=
  Band.pointwise lStar_mem hk

theorem wider_ratios {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Spectrum.widthSlope 2 1 x y = 0 ∧ 0 < Spectrum.widthSlope muStar AStar x y :=
  ⟨Spectrum.widthSlope_RN _ _, Spectrum.widthSlope_pos muStar_lt hx hxy⟩

/-- A uniform strict downward shift, requiring no numerical enclosures. -/
theorem lower_quantiles {x : ℝ} (hx : 0 < x) :
    Spectrum.quantileSlope muStar AStar x < 989/1000 := by
  have hd : 0 < Spectrum.delta muStar AStar := div_pos (sub_pos.mpr muStar_lt) (by norm_num)
  have h := mul_lt_mul_of_pos_left (Spectrum.R_bounds hx).1 hd
  have hg := Band.separation lStar_mem
  change 0.011 < (2-muStar)/4 - (AStar⁻¹ - 1)/2 at hg
  rw [Spectrum.quantileSlope]
  unfold Spectrum.delta at h ⊢
  simp only [div_eq_mul_inv, one_mul] at h hg ⊢
  linarith

end HawkingRadiation
