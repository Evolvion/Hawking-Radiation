import HawkingRadiation.SignExit

/-! # Pointwise replacement of the true endpoint spectrum -/

open Set
noncomputable section
namespace HawkingRadiation.Pack.Schwarzschild

open Response.Endpoint WaveCert

variable {k x A : ℝ} {n j : ℕ} {c t y u : State}

/-- The analytic error and the algebraic approximation error are both
charged against the Planck weight at this frequency. -/
theorem Matched.pointwise (h : Matched k x n c t y u (8/10^13) (5/10^10)) (hk : 0 < k)
    (hb : ∀ C T Y U : Vec, c.Valid n x C → t.Valid n x T → y.Valid n x Y → u.Valid n x U →
      1/3 ≤ ‖dot C Y‖ ∧ ‖variation C T Y U‖ ≤ 250 ∧
        |projected (dot C Y) (variation C T Y U) - A| ≤ 1/10^12) :
    |spectral k - weight k * A| ≤ weight k * (2/10^7) := by
  obtain ⟨C,T,Y,U,hc,ht,hy,hu,hm⟩ := h
  obtain ⟨hp,hg,ha⟩ := hb C T Y U hc ht hy hu
  have he := hm.spectral_bound hk (by norm_num : (0:ℝ) < 33/100)
    ((by norm_num : (33:ℝ)/100+8/10^13 ≤ 1/3).trans hp) hg
  refine (abs_sub_le ..).trans ((add_le_add he (show _ ≤ weight k * (1/10^12) from ?_)).trans ?_)
  · rw [← mul_sub,abs_mul,abs_of_pos (weight_pos hk)]
    exact mul_le_mul_of_nonneg_left ha (weight_pos hk).le
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by norm_num) (weight_pos hk).le

theorem Matched.pointwise_of_count
    (h : Matched k x n c t y u (matchBudget j) (variationBudget j))
    (hk : 0 < k) (hj : j ≤ 500)
    (hb : ∀ C T Y U : Vec, c.Valid n x C → t.Valid n x T → y.Valid n x Y → u.Valid n x U →
      1/3 ≤ ‖dot C Y‖ ∧ ‖variation C T Y U‖ ≤ 250 ∧
        |projected (dot C Y) (variation C T Y U) - A| ≤ 1/10^12) :
    |spectral k - weight k * A| ≤ weight k * (2/10^7) := by
  obtain ⟨_,he,hd⟩ := budgets hj
  exact (h.mono he hd).pointwise hk hb

end HawkingRadiation.Pack.Schwarzschild
