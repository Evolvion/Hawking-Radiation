import HawkingRadiation.Endpoint
import HawkingRadiation.Reference

/-! # A signed support bound with an explicit positive penalty

The slack relative to the zero-temperature support can be negative.
The convex estimate retains its sign and controls the *ordinary*
lapse displacement uniformly for all positive masses.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Support

private theorem log_gap {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a ≤ b) (hb' : b ≤ 1) :
    b-a ≤ log b - log a := by
  have hh := log_le_sub_one_of_pos (div_pos ha hb)
  rw [log_div ha.ne' hb.ne'] at hh
  have hu : a / b ≤ 1 - (b-a) := (div_le_iff₀ hb).mpr (by
    linarith only [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr hb')])
  linarith

theorem lapse_displacement {A : ℝ} (ha : 0 < A) (ha' : A ≤ 1) :
    (A-AStar)^2 ≤ displacement lStar A ^ 2 := by
  have hh : displacement lStar A = log A - log AStar := by
    rw [displacement, AStar, core, log_exp, sub_neg_eq_add]
  rw [hh]
  rcases le_total AStar A with h | h
  · exact pow_le_pow_left₀ (sub_nonneg.mpr h) (log_gap AStar_pos ha h ha') 2
  · rw [← neg_sq, ← neg_sq (log A - _), neg_sub,neg_sub]
    exact pow_le_pow_left₀ (sub_nonneg.mpr h) (log_gap ha AStar_pos h AStar_lt_one.le) 2

def penalty := seriesMoment * muStar

theorem penalty_pos : 0 < penalty := mul_pos moment_pos muStar_pos

/-- The factor 1/8 works on the entire admissible lapse range,
uniformly even below the limiting support. -/
theorem signed_support {μ A : ℝ} (hμ : 0 < μ) (ha : 0 < A) (ha' : A ≤ 1) :
    cost seriesMoment muStar AStar +
      penalty * (slack lStar μ A + (A-AStar)^2/8) ≤ cost seriesMoment μ A := by
  let u := displacement lStar A
  let z := slack lStar μ A
  have hu : u ≤ 2 := by
    unfold u displacement
    linarith [(G_bounds lStar_mem (by norm_num : (0:ℝ) ≤ 1/4)).2,
      log_nonpos ha.le ha']
  have ht := pow_le_pow_left₀ (show 0 ≤ -u/2 + 1 by linarith) (add_one_le_exp (-u/2)) 2
  rw [sq (exp _), ← exp_add, add_halves] at ht
  have hl : 1/2 ≤ lStar := by linarith [lStar_mem.1]
  have hg : 1 + lStar + (z + (A-AStar)^2/8) ≤ exp (lStar*u+z) + lStar*exp (-u) := by
    have hu' : (A-AStar)^2 ≤ u^2 := lapse_displacement ha ha'
    linarith only [mul_le_mul_of_nonneg_left ht (by linarith : 0 ≤ lStar),
      mul_le_mul_of_nonneg_right hl (sq_nonneg u), add_one_le_exp (lStar*u+z),hu']
  rw [muStar, AStar, cost_at_contact lStar_eq, cost_exact hμ ha lStar_eq, penalty, muStar]
  change (1+lStar)*seriesMoment*mass lStar + seriesMoment*mass lStar *
    (z+(A-AStar)^2/8) ≤ seriesMoment*mass lStar * (exp (lStar*u+z)+lStar*exp (-u))
  linarith only [mul_le_mul_of_nonneg_left hg (mul_pos moment_pos (mass_pos lStar)).le]

/-- At fixed radius ρ, the measured mass and the core lapse enter
the temperature-corrected support. -/
def alpha (e : Exterior) := e.A (101/100)
def excess (e : Exterior) (ρ : ℝ) :=
  slack lStar (e.Mg ρ) (alpha e) + e.τ/(2*alpha e)
def excessPos (e : Exterior) (ρ : ℝ) := max (excess e ρ) 0
def atCut (e : Exterior) (ρ : ℝ) := cost seriesMoment (e.Mg ρ) (alpha e)

theorem alpha_pos (e : Exterior) : 0 < alpha e := e.A_pos (by norm_num)

theorem atCut_support (e : Exterior) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    cost seriesMoment muStar AStar + penalty *
      (excess e ρ - e.τ/(2*alpha e) + (alpha e-AStar)^2/8) ≤ atCut e ρ := by
  rw [excess, add_sub_cancel_right]
  exact signed_support (zero_lt_one.trans_le ((e.mass_ge_one hρ).trans (e.M_le_Mg hρ)))
    (alpha_pos _) (e.lapse_le_one (by norm_num))

end HawkingRadiation
