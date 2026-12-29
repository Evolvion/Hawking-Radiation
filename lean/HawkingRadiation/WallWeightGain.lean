import HawkingRadiation.WallGain
import HawkingRadiation.WallWeightMoments

/-! # Integrated gain from the reflecting comparison exterior -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

namespace Score
open ColdBox

/-- The trial polynomial in the variational lower bound for 1/P. -/
def trial (k : ℝ) := 0.5+0.5*k+0.18*k^2

def base (a : ℝ) (J : ℕ → ℝ) :=
  b0 J + a*b1 J + a^2*b2 J + a^3*b3 J

def constantCost (a : ℝ) (J : ℕ → ℝ) :=
  a*(p0 J + a*p1 J + a^2*p2 J + a^3*p3 J + a^4*p4 J)

def spectralCost (a : ℝ) (J : ℕ → ℝ) :=
  a*(q0 J + a*q1 J + a^2*q2 J + a^3*q3 J + a^4*q4 J)

def bound (a c₀ c₂ : ℝ) (J : ℕ → ℝ) :=
  J 0 + a*(base a J - c₀*constantCost a J - c₂*spectralCost a J)

theorem bound_formula (a c₀ c₂ : ℝ) : Formula (bound a c₀ c₂) := by
  have hb : Formula (base a) :=
    ((b0_formula.add (b1_formula.scale a)).add (b2_formula.scale (a^2))).add
      (b3_formula.scale (a^3))
  have hp : Formula (constantCost a) :=
    ((((p0_formula.add (p1_formula.scale a)).add (p2_formula.scale (a^2))).add
      (p3_formula.scale (a^3))).add (p4_formula.scale (a^4))).scale a
  have hq : Formula (spectralCost a) :=
    ((((q0_formula.add (q1_formula.scale a)).add (q2_formula.scale (a^2))).add
      (q3_formula.scale (a^3))).add (q4_formula.scale (a^4))).scale a
  exact (Formula.atom 0).add (((hb.sub (hp.scale c₀)).sub (hq.scale c₂)).scale a)

variable {a A c₀ c₂ k : ℝ}

theorem mean_bound (ha : 0 < a) (hu : a ≤ A) (hb : A ≤ 0.042)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) : 1+score A c₀ c₂*a ≤ bound a c₀ c₂ mom := by
  have hB : B a ≤ base a mom := by
    unfold B base
    linarith only [b0_bound,mul_le_mul_of_nonneg_left b1_bound ha.le,
      mul_le_mul_of_nonneg_left b2_bound (sq_nonneg a),
      mul_le_mul_of_nonneg_left b3_bound (pow_nonneg ha.le 3)]
  have hP : constantCost a mom ≤ P a := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith only [p0_bound,mul_le_mul_of_nonneg_left p1_bound ha.le,
      mul_le_mul_of_nonneg_left p2_bound (sq_nonneg a),
      mul_le_mul_of_nonneg_left p3_bound (pow_nonneg ha.le 3),
      mul_le_mul_of_nonneg_left p4_bound (pow_nonneg ha.le 4)]
  have hQ : spectralCost a mom ≤ Q a := by
    apply mul_le_mul_of_nonneg_left _ ha.le
    linarith only [q0_bound,mul_le_mul_of_nonneg_left q1_bound ha.le,
      mul_le_mul_of_nonneg_left q2_bound (sq_nonneg a),
      mul_le_mul_of_nonneg_left q3_bound (pow_nonneg ha.le 3),
      mul_le_mul_of_nonneg_left q4_bound (pow_nonneg ha.le 4)]
  rw [bound,mom0,mul_comm (score _ _ _)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((uniform ha hu hb h₀ h₂).trans
    (sub_le_sub (sub_le_sub hB (mul_le_mul_of_nonneg_left hP h₀))
      (mul_le_mul_of_nonneg_left hQ h₂))) ha.le)

set_option maxHeartbeats 1000000 in
theorem identity (a c₀ c₂ k : ℝ) :
    bound a c₀ c₂ (monomial k) =
      (1+1.95*(k*a)+4.5*(k*a)^2)*
        (2*(1-a*trial k)-denom a c₀ c₂ k*(1-a*trial k)^2) - 12.5*(k*a)^3 := by
  unfold bound base constantCost spectralCost b0 b1 b2 b3 p0 p1 p2 p3 p4 q0 q1 q2 q3 q4
    monomial trial denom
  ring

/-- Completing the square yields a polynomial lower estimate valid for all
frequencies, including those for which the cubic estimate is negative. -/
theorem point (ha : 0 < a) (hk : 0 < k) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) :
    bound a c₀ c₂ (monomial k) ≤ gainSpectrum a k / denom a c₀ c₂ k := by
  let R := 1+1.95*(k*a)+4.5*(k*a)^2
  let J := 12.5*(k*a)^3
  let y := 1-a*trial k
  let d := denom a c₀ c₂ k
  have he : R-J ≤ gainSpectrum a k := gain_lower ha hk
  have hd : 1 ≤ d := denom_ge h₀ h₂ _ _
  rw [identity,le_div_iff₀ (denom_pos h₀ h₂ _ _)]
  change (R*(2*y-d*y^2)-J)*d ≤ gainSpectrum a k
  have hr : 0 ≤ R := by unfold R; positivity
  have hj : 0 ≤ J := by unfold J; positivity
  linarith only [he,mul_nonneg hr (sq_nonneg (1-d*y)),mul_le_mul_of_nonneg_right hd hj]

end Score

theorem gain {a A c₀ c₂ : ℝ} (ha : 0 < a) (hu : a ≤ A) (hb : A ≤ 0.042)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) :
    1+score A c₀ c₂*a ≤ discounted (gainSpectrum a) a c₀ c₂ := by
  apply (Score.mean_bound ha hu hb h₀ h₂).trans
  have hh := Score.bound_formula a c₀ c₂
  rw [← hh.mean,discounted]
  exact setIntegral_mono_on hh.integrable (discounted_integrable (gain_data ha).finite h₀ h₂ a)
    measurableSet_Ioi (fun _ hk => mul_le_mul_of_nonneg_right (Score.point ha hk h₀ h₂)
      (weight_pos hk).le)

end HawkingRadiation.Uniform.ColdWall
