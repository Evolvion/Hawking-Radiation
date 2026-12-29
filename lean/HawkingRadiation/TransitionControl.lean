import HawkingRadiation.TransitionControlIntegral

/-! # Inverse speed expansion, uniform in the perturbing profile

The optical density itself diverges at the horizon. Fixing the
temperature removes the singular part from its variation, leaving
a uniform inverse-radius bound and a quadratic remainder.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

private theorem inverse_algebra {G F H K m r : ℝ} (hf : 0 < F) (hk : 0 < K)
    (hm : 0 ≤ m) (hr : 0 < r) (he : m ≤ 1/(2*K))
    (h₁ : |G-F| ≤ K*F^2/r*m) (h₂ : |G-F| ≤ F*(K*m))
    (h₃ : |G-F-H| ≤ K*F^2/r*((1+K)*m)*m) :
    |1/G-1/F| ≤ 2*K*m/r ∧
    |1/G-1/F+H/F^2| ≤ (3*K^2+K)*m^2/r := by
  have hc : K*m ≤ 1/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 2*K)).mp he]
  have hg : F/2 ≤ G := by
    have hu := (abs_le.mp h₂).1
    linarith only [hu,mul_le_mul_of_nonneg_left hc hf.le]
  have hp := (half_pos hf).trans_le hg
  have ha : |1/G-1/F| ≤ 2*K*m/r := by
    rw [show 1/G-1/F = -(G-F)/(G*F) by field_simp; ring,
      abs_div,abs_neg,abs_of_pos (mul_pos hp hf)]
    refine (div_le_div₀ (by positivity : 0 ≤ K*F^2/r*m) h₁
      (mul_pos (half_pos hf) hf) (mul_le_mul_of_nonneg_right hg hf.le)).trans_eq ?_
    field_simp
  refine ⟨ha,?_⟩
  have hb : |(G-F)/F| ≤ K*m := by
    rw [abs_div,abs_of_pos hf,div_le_iff₀ hf,mul_comm (K*m)]
    exact h₂
  have hd : |(G-F-H)/F^2| ≤ K*(1+K)*m^2/r := by
    rw [abs_div,abs_of_pos (sq_pos_of_pos hf),div_le_iff₀ (sq_pos_of_pos hf)]
    exact h₃.trans_eq (by ring)
  rw [show 1/G-1/F+H/F^2 = -((1/G-1/F)*((G-F)/F)) + -((G-F-H)/F^2) by
    field_simp; ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_neg,abs_neg,abs_mul]
  exact (add_le_add (mul_le_mul ha hb (abs_nonneg _) (by positivity)) hd).trans_eq (by ring)

theorem inverse_estimate {a b τ : ℝ} (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧ ∀ e : Exterior,
      Localized e a b → e.τ = τ → size e a b ≤ η → ∀ r : ℝ, 1 < r →
      |1/e.g r - 1/Layer.RN τ r| ≤ C * size e a b / r ∧
      |1/e.g r - 1/Layer.RN τ r + speedChange e (Layer.RN τ) a b r / (Layer.RN τ r)^2| ≤
        C * (size e a b)^2 / r := by
  let K := controlConstant a b τ
  have hk : 0 < K := controlConstant_pos ha hab hτ
  refine ⟨3*K^2+2*K,by positivity,1/(2*K),by positivity,?_⟩
  intro e he ht hm r hr
  have hp := zero_lt_one.trans hr
  obtain ⟨h₁,h₂⟩ := inverse_algebra (rn_speed_bounds hτ hr).1 hk he.size_nonneg hp hm
    (he.speed_bound ht hr) (he.relative_speed_bound ht hr) (he.speed_remainder ht hr)
  exact ⟨h₁.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by positivity)) he.size_nonneg) hp.le),
    h₂.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith) (sq_nonneg _)) hp.le)⟩

end HawkingRadiation.Response
