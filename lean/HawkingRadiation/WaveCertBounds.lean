import HawkingRadiation.WaveCertBasic

/-! # The incoming field at large radius from the outgoing flux -/

open Filter Set Real
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

variable {g : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)}

private theorem determinant (x y : ℂ) :
    ‖x*conj y - y*conj x‖ = 2*|wedge x y| := by
  have he : x*conj y-y*conj x = -(2:ℂ)*Complex.I*(wedge x y : ℂ) := by
    apply Complex.ext <;> simp [wedge,Complex.mul_re,Complex.mul_im] <;> ring
  rw [he,norm_mul,norm_mul,norm_neg,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]
  norm_num

private theorem component_le (x y a b : ℂ)
    (h : ‖conj x*a+conj y*b‖ ≤ ‖x*a+y*b‖) :
    |wedge x y| * ‖a‖ ≤ ‖y‖ * ‖x*a+y*b‖ := by
  have he : (x*conj y-y*conj x)*a = conj y*(x*a+y*b)-y*(conj x*a+conj y*b) := by ring
  have hd := norm_sub_le (conj y*(x*a+y*b)) (y*(conj x*a+conj y*b))
  rw [← he,norm_mul,determinant,norm_mul,Complex.norm_conj,norm_mul] at hd
  linarith only [hd,mul_le_mul_of_nonneg_left h (norm_nonneg y)]

theorem field_le {x : ℝ} (ho : Outgoing P) (hi : Incoming Q)
    (ht : 0 < t) (hx : t < x) :
    (k*x)^2 * ‖Q.field x‖ ≤ ‖P.B x‖ * ‖P.W Q x‖ := by
  have he := ho.wall_flux hi ht hx
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at he
  rw [← abs_of_nonneg (sq_nonneg (k*x)),← ho.row_det ht.le hx]
  apply component_le
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  unfold Solution.W at he
  linarith only [he,show 0 ≤ 4*t^2*k^2 by positivity]

theorem N_col_tail (hg : Speed g t) (ho : Outgoing P) (hi : Incoming Q)
    (ht : 0 < t) (hk : 0 < k) (hr : 1 < r) (hz : 1 ≤ t*k*r) :
    N (col Q r) ≤ 100 * ‖P.W Q (t*2)‖ / (t*k*r) := by
  have hx := radius ht hr
  have he := ho.wall_flux hi ht hx
  rw [Complex.normSq_eq_norm_sq,Complex.normSq_eq_norm_sq] at he
  have h : ‖conj (P.F (t*r))*Q.field (t*r)+conj (P.B (t*r))*Q.velocity (t*r)‖ ≤
      ‖P.F (t*r)*Q.field (t*r)+P.B (t*r)*Q.velocity (t*r)‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    unfold Solution.W at he
    linarith only [he,show 0 ≤ 4*t^2*k^2 by positivity]
  have h₁ := component_le _ _ _ _ h
  rw [add_comm _ (conj _ * _),add_comm _ (P.B _ * _)] at h
  have h₂ := component_le _ _ _ _ h
  have he' : wedge (P.B (t*r)) (P.F (t*r)) = -wedge (P.F (t*r)) (P.B (t*r)) := by
    unfold wedge; ring
  rw [he',abs_neg,add_comm _ (P.F _ * _)] at h₂
  have hs := add_le_add h₁ h₂
  rw [← mul_add,← add_mul,ho.row_det ht.le hx,abs_of_nonneg (sq_nonneg _),
    add_comm ‖P.B _‖ ‖P.F _‖] at hs
  have hp := zero_lt_one.trans_le hz
  have hz' : 1 ≤ k*(t*r) := by linarith only [hz]
  have hm := (Response.row_large hg ho hk hx hz').1
  have hu := hs.trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
  rw [show k*(t*r) = t*k*r by ring] at hu
  rw [P.W_eq Q ht.le (radius ht (by norm_num : (1:ℝ) < 2)) hx]
  refine (N_le _).trans ((le_div_iff₀ hp).mpr ?_)
  apply le_of_mul_le_mul_left _ hp
  unfold col Solution.W
  dsimp only
  linarith only [hu]

end HawkingRadiation.WaveCert
