import HawkingRadiation.PrecisionThermalBoxes
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Directed rounding of the thermal inputs -/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Finite.Precision

open HawkingRadiation.Uniform.Warm

def accepted (B : Box) (a b : ℕ) : Prop :=
  a*10^20 ≤ B.1 ∧ B.2 ≤ b*10^20

instance (B : Box) (a b : ℕ) : Decidable (accepted B a b) := by
  unfold accepted
  infer_instance

lemma certificate {B : Box} {x : ℝ} (h : Encl B x) (a b : ℕ) (hc : accepted B a b) :
    x ∈ Icc ((a:ℝ)/10^20) ((b:ℝ)/10^20) := by
  have he (n : ℕ) : (n:ℝ)/10^20 = val (n*10^20) := by
    unfold val S
    push_cast
    ring
  rw [he,he]
  exact ⟨le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc.1) S_pos.le) h.1,
    h.2.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hc.2) S_pos.le)⟩

theorem finite_five : initial five 63 ∈
    Icc 1.03692773977048518293 1.03692773977048518294 := by
  have hh := certificate (fiveSum_ok 63) 103692773977048518293 103692773977048518294
    (by decide +kernel)
  norm_num at hh ⊢
  exact hh

theorem finite_six : initial six 159 ∈
    Icc 0.01285216512158196329 0.01285216512158196330 := by
  have hh := certificate (logSum_ok 159).1 1285216512158196329 1285216512158196330
    (by decide +kernel)
  norm_num at hh ⊢
  exact hh

theorem log_end : log 160 ∈ Icc 5.07517381523382692 5.07517381523382693 := by
  have hh := certificate (logSum_ok 159).2 507517381523382692000 507517381523382693000
    (by decide +kernel)
  norm_num at hh ⊢
  exact hh

def piLog (p : ℕ) : Box :=
  plus (ratio (logDiv 1 3 22) 2 1)
    (logDiv (p-2*10^20) (p+2*10^20) 22)

lemma piLog_ok {p : ℕ} (hl : 2*10^20 ≤ p) (hu : p ≤ 4*10^20) :
    Encl (piLog p) (log (2*((p:ℝ)/10^20))) := by
  have h₁ := (logDiv_ok (by decide : 0 < 3) (by decide : 3*1 ≤ 3) 22).scale 2
    (by decide : 0 < 1)
  have h₂ := logDiv_ok (a := p-2*10^20) (b := p+2*10^20) (by omega) (by omega) 22
  rw [Nat.cast_sub hl] at h₂
  norm_num at h₁
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at h₂
  have hp : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have he : (1+((p:ℝ)-2*10^20)/(p+2*10^20))/(1-((p:ℝ)-2*10^20)/(p+2*10^20)) =
      (p:ℝ)/(2*10^20) := by
    have hh : 0 < 1-((p:ℝ)-2*10^20)/(p+2*10^20) := by
      rw [sub_pos,div_lt_iff₀ (by positivity)]
      linarith
    field_simp
    ring
  rw [he] at h₂
  have hr : log (2*((p:ℝ)/10^20)) = log 2*2+log ((p:ℝ)/(2*10^20)) := by
    rw [show 2*((p:ℝ)/10^20) = 2^2*((p:ℝ)/(2*10^20)) by ring,
      log_mul (by norm_num) (by positivity),log_pow]
    push_cast
    ring
  rw [hr]
  exact h₁.add h₂

theorem log_two_pi : log (2*π) ∈ Icc 1.83787706640934548354 1.83787706640934548358 := by
  have hh₁ := certificate (piLog_ok (by decide : 2*10^20 ≤ 314159265358979323846)
    (by decide)) 183787706640934548354 183787706640934548358 (by decide +kernel)
  have hh₂ := certificate (piLog_ok (by decide : 2*10^20 ≤ 314159265358979323847)
    (by decide)) 183787706640934548354 183787706640934548358 (by decide +kernel)
  refine ⟨le_trans ?_ (log_le_log (by positivity : 0 < 2*(3.14159265358979323846:ℝ))
    (mul_le_mul_of_nonneg_left pi_gt_d20.le (by norm_num))),
    (log_le_log (by positivity) (mul_le_mul_of_nonneg_left pi_lt_d20.le (by norm_num))).trans ?_⟩
  · norm_num at hh₁ ⊢
    exact hh₁.1
  norm_num at hh₂ ⊢
  exact hh₂.2

end HawkingRadiation.Finite.Precision
