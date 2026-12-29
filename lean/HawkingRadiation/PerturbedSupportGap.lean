import HawkingRadiation.Barrier

/-! # Perturbation of the supporting inequality on a closed parameter interval -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Support

/-- The extra quadratic term costs only second order in δ and keeps
the comparison valid as l approaches either end of the calibration interval. -/
def adjusted (l δ : ℝ) := l + δ + 1000000 * δ^2
def adjustedK (l δ c : ℝ) := K l c - δ * G l c
def adjustedSlope (l δ c : ℝ) := kappa l c - δ * (1 / D (X l c) c)

variable {l δ c x : ℝ}

theorem adjusted_pos (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000) :
    0 < adjusted l δ := by
  unfold adjusted
  linarith only [hl.1,(abs_le.mp hd).1,sq_nonneg δ]

theorem dAdjustedK (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hc : c ∈ Icc (0:ℝ) (1/4)) : HasDerivAt (adjustedK l δ) (adjustedSlope l δ c) c :=
  (hasDerivAt_K hl hc).fun_sub ((hasDerivAt_G hl hc).const_mul δ)

private theorem control (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hc : c ∈ Icc (0:ℝ) (1/4)) : |δ * (1 / D (X l c) c)| ≤ |δ| := by
  have hh := inv_D_bounds hl hc
  rw [abs_mul,abs_of_pos (by linarith only [hh.1] : 0 < 1 / D (X l c) c)]
  exact mul_le_of_le_one_right (abs_nonneg _) (by linarith only [hh.2])

theorem adjustedSlope_lower (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000)
    (hc : c ∈ Icc (0:ℝ) (1/4)) : 1/10 ≤ adjustedSlope l δ c := by
  unfold adjustedSlope
  linarith only [((abs_le.mp ((control hl hc).trans hd)).2),(kappa_bounds hl hc).1]

private theorem factor (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hc : c ∈ Icc (0:ℝ) (1/4)) (hx : 1/2 ≤ x) :
    ∃ B, |B| ≤ 20 ∧ D x c - D (X l c) c = 4*(x-X l c)^2 + (x-X l c)*B := by
  have hX := X_mem hl hc
  have hx₀ : 0 < x := by linarith
  have hX₀ : 0 < X l c := by linarith [hX.1]
  have h₁ : 0 ≤ 8*c^2/(x*X l c) := by positivity
  have h₂ : 8*c^2/(x*X l c) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith only [hc.1,hc.2,mul_le_mul hx hX.1.le (by norm_num) hx₀.le]
  refine ⟨8*X l c-(5+4*c)+8*c^2/(x*X l c),abs_le.mpr ?_,?_⟩
  · constructor <;> linarith only [h₁,h₂,hX.1,hX.2,hc.1,hc.2]
  · unfold D
    field_simp
    ring

private theorem remainder {u z B : ℝ} (hd : |δ| ≤ 1/10000)
    (hu : |u| ≤ |δ|) (hB : |B| ≤ 20) :
    u * (4*z^2+z*B) ≤ z^2/25 + 1000000*δ^2 := by
  have h₁ := mul_le_mul_of_nonneg_right ((abs_le.mp hu).2.trans hd)
    (show 0 ≤ 4*z^2 by positivity)
  have h₂ : u*(z*B) ≤ |δ| * (|z| * 20) := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_mul hu (mul_le_mul_of_nonneg_left hB (abs_nonneg _))
      (by positivity) (abs_nonneg _)
  have h₃ := sq_nonneg (|z|/10-100*|δ|)
  have h₄ : 20 * |δ| * |z| ≤ z^2/100+10000*δ^2 := by
    rw [← sq_abs z,← sq_abs δ]
    nlinarith only [h₃]
  linarith only [h₁,h₂,h₄,sq_nonneg z,sq_nonneg δ]

theorem adjusted_support (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000)
    (hc : c ∈ Icc (0:ℝ) (1/4)) (hx : 1/2 ≤ x) :
    0 ≤ adjustedSlope l δ c * D x c - N x c + adjusted l δ := by
  obtain ⟨B,hB,h⟩ := factor hl hc hx
  have hh := remainder (z:=x-X l c) hd (control hl hc) hB
  have hD := D_X_pos hl hc
  rw [← h,mul_sub,mul_assoc δ _ (D (X l c) c),div_mul_cancel₀ _ hD.ne',mul_one] at hh
  unfold adjustedSlope adjusted
  linarith only [hh,supporting_gap hl hc hx]

end HawkingRadiation.Support
