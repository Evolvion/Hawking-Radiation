import HawkingRadiation.PrecisionThermal
import HawkingRadiation.PrecisionGeometryData

/-! # Logarithm and polynomial bounds at the inner join -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

namespace Core

open HawkingRadiation.Finite.Precision

theorem root_right : root.atC (1/4) = 2.3453931307712168663015035334 := by
  rw [root.right,show Poly.point 1 root.coeff = 23453931307712168663015035334 by decide +kernel,
    show root.digits = 28 by rfl]
  norm_num

private lemma log2 : log 2 ∈ Icc 0.69314718055994530941 0.69314718055994530942 := by
  have hh := certificate (logDiv_ok (by decide : 0 < 3) (by decide : 3*1 ≤ 3) 22)
    69314718055994530941 69314718055994530942 (by decide +kernel)
  norm_num at hh ⊢
  exact hh

private lemma log_min : 1.98085903525420359554 ≤ log (2*3.6244837149241702) := by
  have hh := certificate (piLog_ok (by decide : 2*10^20 ≤ 362448371492417020000)
    (by decide)) 198085903525420359554 198085903525420359555 (by decide +kernel)
  norm_num at hh ⊢
  exact hh.1

private lemma log_max : log (2*3.6244837149241718) ≤ 1.98085903525420403699 := by
  have hh := certificate (piLog_ok (by decide : 2*10^20 ≤ 362448371492417180000)
    (by decide)) 198085903525420403698 198085903525420403699 (by decide +kernel)
  norm_num at hh ⊢
  exact hh.2

theorem logarithm {y : ℝ} (hy : y ∈ Icc 3.6244837149241702 3.6244837149241718) :
    log y ∈ Icc 1.2877118546942582 1.2877118546942588 := by
  have hp : 0 < y := by linarith [hy.1]
  have hl := log_min.trans (log_le_log (by norm_num) (mul_le_mul_of_nonneg_left hy.1
    (by norm_num : (0:ℝ) ≤ 2)))
  have hu := (log_le_log (by positivity) (mul_le_mul_of_nonneg_left hy.2
    (by norm_num : (0:ℝ) ≤ 2))).trans log_max
  rw [log_mul (by norm_num) hp.ne'] at hl hu
  exact ⟨by linarith only [hl,log2.2],by linarith only [hu,log2.1]⟩

/-- After substituting u = 1/(A d), collect the constant and linear
coefficients of the negative primitive in the shift parameter. -/
def C (d L : ℝ) := 6*L+4*d+d^2/2-1/(2*d^2)-4/d
def D (d L : ℝ) := 4*L+6*d+2*d^2+d^3/3-1/d-4

lemma mono {d e L M : ℝ} (hp : 0 < d) (hd : d ≤ e) (hL : L ≤ M) :
    C d L ≤ C e M ∧ D d L ≤ D e M := by
  unfold C D
  constructor <;> gcongr

lemma bounds {A d : ℝ} (ha : A ∈ Icc 0.9820356580089375 0.9820356580089378)
    (hd : d ∈ Icc 3.69078626154243353 3.69078626154243394) :
    C d (log (A*d))/A^2 ∈ Icc 29.220299283244585 29.220299283244615 ∧
    D d (log (A*d))/A ∈ Icc 68.25305885582926 68.25305885582932 := by
  have hp : 0 < A := by linarith [ha.1]
  have hq : 0 < d := by linarith [hd.1]
  have hl := logarithm (y := A*d)
    ⟨le_trans (by norm_num) (mul_le_mul ha.1 hd.1 (by norm_num) hp.le),
     le_trans (mul_le_mul ha.2 hd.2 hq.le (by norm_num)) (by norm_num)⟩
  have h₁ := mono (by norm_num) hd.1 hl.1
  have h₂ := mono hq hd.2 hl.2
  have h₃ := pow_le_pow_left₀ (by norm_num) ha.1 2
  have h₄ := pow_le_pow_left₀ hp.le ha.2 2
  rw [mem_Icc,mem_Icc,le_div_iff₀ (by positivity),le_div_iff₀ hp,div_le_iff₀ (by positivity),
    div_le_iff₀ hp]
  unfold C D at h₁ h₂ ⊢
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · linarith only [h₁.1,h₄]
  · linarith only [h₂.1,h₃]
  · linarith only [h₁.2,ha.2]
  · linarith only [h₂.2,ha.1]

end Core
end HawkingRadiation.Precision.Harmonic
