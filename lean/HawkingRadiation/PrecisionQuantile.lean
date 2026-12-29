import HawkingRadiation.PrecisionQuantileCuts
import Mathlib.Algebra.Order.Round

/-! # Enclosures and eight-decimal roundings for energy-quartile widths -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Quartile

/-- Leading, unperturbed Planck energy-quartile ratio. -/
theorem ratio : x3 / x1 ∈ Icc 2.12185111166573 2.12185111166575 := by
  obtain ⟨hl,hu⟩ := first.1
  obtain ⟨ha,hb⟩ := third.1
  have hp : 0 < x1 := by linarith
  rw [mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor <;> linarith

theorem difference : R2 x3 - R2 x1 ∈ Icc 0.12047086075790 0.12047086075798 := by
  obtain ⟨hl,hu⟩ := first.2.2
  obtain ⟨ha,hb⟩ := third.2.2
  exact ⟨by linarith,by linarith⟩

theorem linear {μ A : ℝ}
    (hμ : μ ∈ Icc 1.9165496219634224 1.9165496219634235)
    (hA : A ∈ Icc 0.9820356580089375 0.9820356580089378) :
    widthSlope μ A x1 x3 ∈ Icc 0.00206207667716 0.00206207667717 := by
  rw [widthSlope_eq]
  have h₁ : (2/0.9820356580089378 - 1.9165496219634235)/4 ≤ delta μ A :=
    div_le_div_of_nonneg_right
      (sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by linarith [hA.1]) hA.2)
        hμ.2) (by norm_num)
  have h₂ : delta μ A ≤ (2/0.9820356580089375 - 1.9165496219634224)/4 :=
    div_le_div_of_nonneg_right
      (sub_le_sub (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hA.1)
        hμ.1) (by norm_num)
  have hl := sub_le_sub first.2.1.1 third.2.1.2
  have hu := sub_le_sub first.2.1.2 third.2.1.1
  exact ⟨le_trans (by norm_num) (mul_le_mul h₁ hl (by norm_num) (by linarith)),
    le_trans (mul_le_mul h₂ hu (by linarith) (by norm_num)) (by norm_num)⟩

/-- The measured logarithmic coefficient in the charged family. -/
theorem charged : (20/7)*(R2 x3 - R2 x1) ∈ Icc 0.34420245930 0.34420245932 := by
  obtain ⟨hl,hu⟩ := difference
  exact ⟨by linarith,by linarith⟩

theorem charged_round : round (10^8*((20/7)*(R2 x3 - R2 x1))) = 34420246 := by
  obtain ⟨hl,hu⟩ := charged
  rw [round_eq_iff,mem_Ico]
  push_cast
  constructor <;> linarith

theorem optimum {κ : ℝ} (hκ : κ ∈ Icc 3.08234659822741 3.08234659822744) :
    κ*(R2 x3 - R2 x1) ∈ Icc 0.37133294784 0.37133294785 := by
  obtain ⟨hl,hu⟩ := difference
  exact ⟨le_trans (by norm_num) (mul_le_mul hκ.1 hl (by norm_num) (by linarith [hκ.1])),
    le_trans (mul_le_mul hκ.2 hu (by linarith) (by norm_num)) (by norm_num)⟩

theorem optimum_round {κ : ℝ} (hκ : κ ∈ Icc 3.08234659822741 3.08234659822744) :
    round (10^8*(κ*(R2 x3 - R2 x1))) = 37133295 := by
  obtain ⟨hl,hu⟩ := optimum hκ
  rw [round_eq_iff,mem_Ico]
  push_cast
  constructor <;> linarith

/-- Both coefficients for the minimizing family from geometric input only. -/
theorem widths {μ A b : ℝ}
    (hμ : μ ∈ Icc 1.9165496219634224 1.9165496219634235)
    (hA : A ∈ Icc 0.9820356580089375 0.9820356580089378)
    (hb : b ∈ Icc (-0.0024056936107100) (-0.0024056936106984)) :
    widthSlope μ A x1 x3 ∈ Icc 0.00206207667716 0.00206207667717 ∧
    round (10^8*(Finite.kappa μ A b 0*(R2 x3 - R2 x1))) = 37133295 :=
  ⟨linear hμ hA,optimum_round (Finite.kappa_enclosure hμ hA hb)⟩

end HawkingRadiation.Spectrum.Quartile
