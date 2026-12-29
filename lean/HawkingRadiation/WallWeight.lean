import HawkingRadiation.WallWeightOrder
import HawkingRadiation.WallWeightGain

/-! # Integrated gain at a physical crossing -/

noncomputable section
namespace HawkingRadiation.Uniform.ColdWall
open Transfer

theorem wall_gain {e : Exterior} {t a A c₀ c₂ : ℝ} (ht : 0 < t) (ha : t < a)
    (hs : thermal e t a ≤ 0.35) (hu : a ≤ A) (hb : A ≤ 0.042)
    (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) (hα : c₂*A^2 ≤ 0.005) :
    1+score A c₀ c₂*a ≤ discounted (wallSpectrum e t a) a c₀ c₂ := by
  have hp := ht.trans ha
  have he : c₂*a^2/(1+c₀*a^2) ≤ 0.005 := by
    refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.le hu 2) h₂).trans hα
  exact (gain hp hu hb h₀ h₂).trans (discounted_order ht ha hs h₀ h₂ he)

end HawkingRadiation.Uniform.ColdWall
