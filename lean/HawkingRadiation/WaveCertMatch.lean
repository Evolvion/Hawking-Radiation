import HawkingRadiation.WaveCertPanel
import HawkingRadiation.WaveCertRow

/-! # Error in the physical matching determinant -/

open Filter Set Real
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

variable {g : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)}

theorem dot_scale (u v : Vec) (z w : ℂ) :
    dot (z • u) (w • v) = (z*w)*dot u v := by
  simp only [dot, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem dot_perturb (u v a b : Vec) :
    |‖dot u v‖ - ‖dot a b‖| ≤ N (u-a) * N v + N a * N (v-b) := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  have hd : dot u v - dot a b = dot (u-a) v + dot a (v-b) := by
    simp only [dot, Prod.fst_sub, Prod.snd_sub]
    ring
  rw [hd]
  exact (norm_add_le _ _).trans (add_le_add (dot_le _ _) (dot_le _ _))

/-- The phases at the two ends are independent. The determinant is
evaluated on physical row and column vectors at their common radius. -/
theorem match_error {C U : Vec} {εC εU : ℝ}
    (hi : Incoming Q) (ht : 0 < t) (hr : 1 < r)
    (hc : Close (row P r) C εC) (hu : Close (col Q r) U εU) :
    |‖P.W Q (t*r)‖ - ‖dot C U‖| ≤ 2*εC + N C * εU := by
  obtain ⟨z,hz,hc'⟩ := hc
  obtain ⟨w,hw,hu'⟩ := hu
  have hh := dot_perturb (z • row P r) (w • col Q r) C U
  rw [dot_scale, norm_mul, norm_mul, hz, hw, one_mul, one_mul, dot_eq, N_mul, hw, one_mul] at hh
  rw [mul_comm 2]
  exact hh.trans (add_le_add (mul_le_mul hc' (N_col hi ht hr) (N_nonneg _) ((N_nonneg _).trans hc'))
    (mul_le_mul_of_nonneg_left hu' (N_nonneg _)))

theorem inv_sq_error {u v m : ℝ} (hm : 0 < m) (hu : m ≤ u) (hv : m ≤ v) :
    |1/u^2 - 1/v^2| ≤ 2 * |u-v| / m^3 := by
  have hp := hm.trans_le hu
  have hq := hm.trans_le hv
  have he : 1/u^2 - 1/v^2 = (v-u)*(1/(u^2*v)+1/(u*v^2)) := by
    field_simp
    ring
  rw [he, abs_mul, abs_sub_comm v u, abs_of_nonneg (by positivity : 0 ≤ 1/(u^2*v)+1/(u*v^2)),
    show 2 * |u-v| / m^3 = |u-v| * (1/m^3 + 1/m^3) by ring]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (abs_nonneg _)
  · exact one_div_le_one_div_of_le (by positivity)
      (by rw [pow_succ]; gcongr)
  · exact one_div_le_one_div_of_le (by positivity)
      (by rw [pow_succ']; gcongr)

end HawkingRadiation.WaveCert
