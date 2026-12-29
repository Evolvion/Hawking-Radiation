import HawkingRadiation.PrecisionGeometryError
import HawkingRadiation.Transfer

/-! # Uniform validation of the calibration primitives

The derivative is checked on the entire charge interval, including
the two boundaries. The constant term is checked separately.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Precision
open Support

variable {l c : ℝ}

theorem primitive_error {F : ℝ → ℝ} {a b : ℝ}
    (hc : c ∈ Icc (0:ℝ) (1/4)) (ha : 0 ≤ a)
    (h₀ : |F 0| ≤ b)
    (hd : ∀ x ∈ Icc (0:ℝ) (1/4), ∃ d, HasDerivAt F d x ∧ |d| ≤ a) :
    |F c| ≤ b + a/4 := by
  have hh : (0:ℝ) ∈ Icc (0:ℝ) (1/4) := by norm_num
  have hl : MonotoneOn (fun x => F x + a*x) (Icc (0:ℝ) (1/4)) := by
    refine Transfer.mono_of_deriv (convex_Icc _ _) ?_
    intro x hx
    obtain ⟨d,h,hb⟩ := hd x hx
    exact ⟨_,h.fun_add ((hasDerivAt_id' x).const_mul a),by linarith [(abs_le.mp hb).1]⟩
  have hu : AntitoneOn (fun x => F x - a*x) (Icc (0:ℝ) (1/4)) := by
    refine Transfer.anti_of_deriv (convex_Icc _ _) ?_
    intro x hx
    obtain ⟨d,h,hb⟩ := hd x hx
    exact ⟨_,h.fun_sub ((hasDerivAt_id' x).const_mul a),by linarith [(abs_le.mp hb).2]⟩
  rw [abs_le]
  constructor <;> linarith only [hl hh hc hc.1,hu hh hc hc.1,(abs_le.mp h₀).1,(abs_le.mp h₀).2,
    mul_le_mul_of_nonneg_left hc.2 ha]

theorem gl_left : gl.atC 0 = 1779/10^28 := by
  rw [gl.left,show Poly.point (-1) gl.coeff = 1779 by decide +kernel,
    show gl.digits = 28 by rfl]
  norm_num

theorem nl_left : nl.atC 0 = 1117/10^28 := by
  rw [nl.left,show Poly.point (-1) nl.coeff = 1117 by decide +kernel,
    show nl.digits = 28 by rfl]
  norm_num

theorem gl_right : gl.atC (1/4) = 0.0181276596688592062265277241 := by
  rw [gl.right,show Poly.point 1 gl.coeff = 181276596688592062265277241 by decide +kernel,
    show gl.digits = 28 by rfl]
  norm_num

theorem nl_right : nl.atC (1/4) = 0.0426206830851413504335024477 := by
  rw [nl.right,show Poly.point 1 nl.coeff = 426206830851413504335024477 by decide +kernel,
    show nl.digits = 28 by rfl]
  norm_num

theorem hasDerivAt_T (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    HasDerivAt (T l) (N (X l c) c / D (X l c) c) c := by
  refine ((hasDerivAt_K hl hc).fun_add ((hasDerivAt_G hl hc).const_mul l)).congr_deriv ?_
  unfold kappa
  ring

theorem G_error (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |G l c-gl.atC c| ≤ 1/10^24 + error l/4 := by
  refine primitive_error (F := fun x => G l x-gl.atC x) hc (error_pos l).le ?_ ?_
  · rw [G_zero,gl_left]
    norm_num
  · exact fun x hx => ⟨_,(hasDerivAt_G hl hx).fun_sub (gl.deriv_atC x),g_error hl hx⟩

theorem T_error (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |T l c-nl.atC c| ≤ 1/10^24 + error l/4 := by
  refine primitive_error (F := fun x => T l x-nl.atC x) hc (error_pos l).le ?_ ?_
  · rw [T,K_zero,G_zero,nl_left]
    norm_num
  · exact fun x hx => ⟨_,(hasDerivAt_T hl hx).fun_sub (nl.deriv_atC x),n_error hl hx⟩

end HawkingRadiation.Precision
