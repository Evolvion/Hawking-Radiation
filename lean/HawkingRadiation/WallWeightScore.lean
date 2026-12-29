import HawkingRadiation.ColdWallData

/-! # A rational score for the comparison spectrum -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

/-- Lower gain per unit wall radius throughout a box ending at A. -/
def score (A c₀ c₂ : ℝ) :=
  min 7.47284 (7.47284+28.97*A-2178.01*A^2-14975.25*A^3) -
    c₀*A*(1-4.1271*A+17.605*A^2-1069.58*A^3+14975.25*A^4) -
    c₂*A*(34.38471-493.24*A+2034.19*A^2-168782.65*A^3+5728133*A^4)

namespace Score

def B (a : ℝ) := 7.47284+28.97*a-2178.01*a^2-14975.25*a^3
def P (a : ℝ) := a*(1-4.1271*a+17.605*a^2-1069.58*a^3+14975.25*a^4)
def Q (a : ℝ) := a*(34.38471-493.24*a+2034.19*a^2-168782.65*a^3+5728133*a^4)

variable {a A c₀ c₂ : ℝ}

theorem floor (ha : 0 < a) (hu : a ≤ A) : min 7.47284 (B A) ≤ B a := by
  have hp := ha.trans_le hu
  have hh : a*B A+(A-a)*7.47284 ≤ A*B a := by
    rw [← sub_nonneg,show A*B a-(a*B A+(A-a)*7.47284) =
      a*A*(A-a)*(2178.01+14975.25*(a+A)) by unfold B; ring]
    have := sub_nonneg.mpr hu
    positivity
  apply le_of_mul_le_mul_left _ hp
  linarith only [hh,mul_le_mul_of_nonneg_left (min_le_left (7.47284:ℝ) (B A)) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (min_le_right (7.47284:ℝ) (B A)) ha.le]

theorem monoP : MonotoneOn P (Icc 0 0.042) := by
  refine mono_of_deriv (convex_Icc _ _) ?_
  intro a ha
  have hp := ha.1
  have hu := sub_nonneg.mpr ha.2
  have h := hasDerivAt_id' a
  have h₀ := (h.const_mul 4.1271).const_sub 1
  have h₁ := (h₀.fun_add ((h.fun_pow 2).const_mul 17.605)).fun_sub
    ((h.fun_pow 3).const_mul 1069.58)
  refine ⟨_,h.fun_mul (h₁.fun_add ((h.fun_pow 4).const_mul 14975.25)),?_⟩
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (0.042:ℝ)^5)
  refine le_of_le_of_eq (show 0 ≤ 1*a^0*(0.042-a)^5 +
    4.6533236*a^1*(0.042-a)^4 +
    8.70646006*a^2*(0.042-a)^3 +
    7.88246640784*a^3*(0.042-a)^2 +
    3.4918391633*a^4*(0.042-a)^1 +
    0.66250921546*a^5*(0.042-a)^0 by positivity) ?_
  norm_num
  ring

theorem monoQ : MonotoneOn Q (Icc 0 0.042) := by
  refine mono_of_deriv (convex_Icc _ _) ?_
  intro a ha
  have hp := ha.1
  have hu := sub_nonneg.mpr ha.2
  have h := hasDerivAt_id' a
  have h₀ := (h.const_mul 493.24).const_sub 34.38471
  have h₁ := (h₀.fun_add ((h.fun_pow 2).const_mul 2034.19)).fun_sub
    ((h.fun_pow 3).const_mul 168782.65)
  refine ⟨_,h.fun_mul (h₁.fun_add ((h.fun_pow 4).const_mul 5728133)),?_⟩
  apply nonneg_of_mul_nonneg_left _ (by positivity : 0 < (0.042:ℝ)^5)
  refine le_of_le_of_eq (show 0 ≤ 34.38471*a^0*(0.042-a)^5 +
    130.49139*a^1*(0.042-a)^4 +
    188.88339348*a^2*(0.042-a)^3 +
    77.5298645472*a^3*(0.042-a)^2 +
    27.57260137224*a^4*(0.042-a)^1 +
    42.81945030504*a^5*(0.042-a)^0 by positivity) ?_
  norm_num
  ring

theorem uniform (ha : 0 < a) (hu : a ≤ A) (hb : A ≤ 0.042) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) :
    score A c₀ c₂ ≤ B a - c₀*P a - c₂*Q a := by
  have hx : a ∈ Icc (0:ℝ) 0.042 := ⟨ha.le,hu.trans hb⟩
  have hy : A ∈ Icc (0:ℝ) 0.042 := ⟨ha.le.trans hu,hb⟩
  have hh := sub_le_sub (sub_le_sub (floor ha hu)
    (mul_le_mul_of_nonneg_left (monoP hx hy hu) h₀))
    (mul_le_mul_of_nonneg_left (monoQ hx hy hu) h₂)
  apply le_trans _ hh
  unfold score P Q B
  exact le_of_eq (by ring)

end Score
end HawkingRadiation.Uniform.ColdWall
