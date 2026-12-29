import HawkingRadiation.ColdWallHigh

/-! # Integrating the large-frequency loss -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

variable {e : Exterior} {a r R t k q b d u T ρ H K A c₀ c₂ : ℝ}
variable {P Z : Solution (thermal e t) k (Ioi t)} {w : Wave (thermal e t) k (Ioi t)}

def major (k : ℝ) := 500*26^4*exp (-4)*exp ((-11/13)*k)

def high (k : ℝ) := (Ioi (26:ℝ)).indicator major k

theorem exp_26 : 2.71^26 ≤ exp 26 := by
  have he := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71)
    (by linarith [exp_one_gt_d9] : (2.71:ℝ) ≤ exp 1) 26
  rw [← exp_nat_mul] at he
  simpa only [Nat.cast_ofNat,mul_one] using he

theorem high_major (hk : 26 ≤ k) : 3100*k*weight k ≤ 500*k^4*exp (-k) := by
  have hk₀ : 0 < k := by linarith
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hk₀)
  have he := exp_pos k
  have hn : (100:ℝ) ≤ exp k := by
    exact (by norm_num : (100:ℝ) ≤ 2.71^26).trans (exp_26.trans (exp_le_exp.mpr hk))
  have hπ := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3.14)
    (by linarith [pi_gt_d20] : (3.14:ℝ) ≤ π) 4
  unfold weight Spectrum.p
  rw [exp_neg]
  field_simp
  linarith only [hn,mul_le_mul_of_nonneg_right hπ hp.le]

theorem high_bound (hk : 26 < k) : 3100*k*weight k ≤ high k := by
  have hk₀ : 0 < k := by linarith
  have he : k ≤ 26*exp ((k-26)/26) := by linarith [add_one_le_exp ((k-26)/26)]
  have hj := pow_le_pow_left₀ hk₀.le he 4
  rw [mul_pow,← exp_nat_mul] at hj
  rw [high,indicator_of_mem (show k ∈ Ioi (26:ℝ) from hk)]
  refine (high_major hk.le).trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 500)) (exp_pos _).le).trans ?_)
  unfold major
  rw [← mul_assoc, mul_assoc (500*26^4),← exp_add,mul_assoc (500*26^4),← exp_add]
  norm_num
  apply le_of_eq
  ring_nf

theorem high_nonneg (k : ℝ) : 0 ≤ high k :=
  indicator_nonneg (fun _ _ => by unfold major; positivity) _

theorem high_int : IntegrableOn high (Ioi 0) :=
  ((integrableOn_exp_mul_Ioi (by norm_num : (-11:ℝ)/13 < 0) 0).const_mul
    (500*26^4*exp (-4))).indicator measurableSet_Ioi

theorem high_integral : (∫ k in Ioi 0, high k) ≤ 0.0015 := by
  have he : exp (-4)*exp (-11/13*26) = (exp 26)⁻¹ := by
    rw [← exp_add,← exp_neg]
    norm_num
  unfold high
  rw [setIntegral_indicator measurableSet_Ioi,
    inter_eq_self_of_subset_right (Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 26))]
  unfold major
  rw [integral_const_mul,integral_exp_mul_Ioi (by norm_num : (-11:ℝ)/13 < 0)]
  have hp := exp_pos 26
  field_simp at he
  apply le_of_mul_le_mul_left _ hp
  linarith only [he,exp_26]

theorem high_loss (hs : t = horizonScale e) (ht : 0 < t) (hk : 26 < k)
    (hw : ColdBox.Wall (thermal e t) t a) (h₀ : 0 ≤ c₀) (h₂ : 0 ≤ c₂) :
    diff e t a c₀ c₂ k ≤ a*high k := by
  have hk₀ : 0 < k := by linarith
  refine (mul_le_mul_of_nonneg_right (high_point hs ht hk.le hw h₀ h₂)
    (weight_pos hk₀).le).trans ?_
  linarith only [mul_le_mul_of_nonneg_left (high_bound hk) (ht.trans hw.start).le]

end HawkingRadiation.Uniform.ColdWall
