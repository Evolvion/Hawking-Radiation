import HawkingRadiation.ColdBoxData
import HawkingRadiation.ColdWallVariation

/-! # Sufficient certificates for a comparison with a reflecting boundary -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

open ColdBox

def Q (x T H q ρ : ℝ) :=
  let S := q+ρ*H*x^2/2
  ρ*T^2+H*(S+√(x^2*ρ^2*T^2+S^2))

def Low (g : ℝ → ℝ) (t a c₀ K cost : ℝ) : Prop :=
  ∃ l A h₁ R u v z p q p₀ T : ℝ, Chain g a l A K h₁ R u v z p ∧
    0 ≤ l ∧ l ≤ a ∧ a ≤ A ∧ 0 < K ∧ (t/a)^2 ≤ q ∧ p₀ ≤ u ∧ 0.538 ≤ p₀ ∧ K*R ≤ 1.2 ∧
    1/h₁+max (l*z/u) (A*z/u) ≤ T ∧ 0 ≤ T ∧ T*K*A+2*q ≤ 0.4 ∧ (T*K)^2 ≤ c₀ ∧
    0.882/(p₀^3*R^4) ≤ cost ∧ K*A ≤ 0.33

def Mid (g : ℝ → ℝ) (t a c₀ c₂ k : ℝ) : Prop :=
  ∃ l A K h₁ R u v z p q T H ρ : ℝ, Chain g a l A K h₁ R u v z p ∧
    0 ≤ l ∧ l ≤ a ∧ a ≤ A ∧ k ≤ K ∧ (t/a)^2 ≤ q ∧ 1/h₁+max (l*z/u) (A*z/u) ≤ T ∧
    (exp (V g R / k) ≤ H*(k*R*u)^2 ∨ k*R ≤ 1.2 ∧ 3.23^2 ≤ H*(k*R)^4*u^2) ∧
    min 1 (0.41+0.82*(K*A)^2) ≤ ρ ∧ 0 ≤ T ∧ 0 ≤ H ∧
    Q (K*A) T H q ρ*K^2 ≤ c₀+c₂*k^2*(1+k^2/50)

end HawkingRadiation.Uniform.ColdWall
