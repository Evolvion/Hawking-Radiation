import HawkingRadiation.PrecisionVacuumInputs

/-! # Vacuum contribution at the outer edge of the layer -/

open Set Real
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

namespace Vacuum

private def positivePart (m r l : ℝ) := r^2+3*m*r+(11/3)*m^2*l
private def subtraction (m f : ℝ) := 2*m^2*f

private theorem positivePart_mono {m n r s l t : ℝ} (hm : 0 ≤ m) (hr : 0 ≤ r) (hl : 0 ≤ l)
    (hmn : m ≤ n) (hrs : r ≤ s) (hlt : l ≤ t) :
    positivePart m r l ≤ positivePart n s t := by
  have hn := hm.trans hmn
  unfold positivePart
  gcongr

private theorem subtraction_mono {m n f g : ℝ} (hm : 0 ≤ m) (hf : 0 ≤ f)
    (hmn : m ≤ n) (hfg : f ≤ g) : subtraction m f ≤ subtraction n g := by
  unfold subtraction
  gcongr

theorem primitive_bound :
    V (Stability.radius 0) ∈ Icc 75.20941814795519 75.20941814795522 := by
  have hr := lt_trans (by norm_num : (0:ℝ) < 2) (radius_pos left)
  have hl := le_trans (by norm_num : (0:ℝ) ≤ 1.6787819368019950) join_log.1
  have hf := le_trans (by norm_num : (0:ℝ) ≤ 0.94367019467462475) join_poly.1
  have h₁ := positivePart_mono (by norm_num) (by norm_num) (by norm_num)
    join_mu.1 join_r.1 join_log.1
  have h₂ := positivePart_mono muStar_pos.le hr.le hl join_mu.2 join_r.2 join_log.2
  have h₃ := subtraction_mono (by norm_num) (by norm_num) join_mu.1 join_poly.1
  have h₄ := subtraction_mono muStar_pos.le hf join_mu.2 join_poly.2
  have he : 2*muStar/Stability.radius 0 = 2/x 0 := by
    rw [r0_eq]
    have := muStar_pos
    field_simp
  rw [V,he]
  refine ⟨le_trans ?_ (sub_le_sub h₁ h₄),le_trans (sub_le_sub h₂ h₃) ?_⟩ <;>
    norm_num [positivePart,subtraction]

end Vacuum

theorem V_at_join : |V (Stability.radius 0) - 75.20941814795520704| ≤ 1 / 10^13 := by
  rw [abs_le]
  constructor <;> linarith only [Vacuum.primitive_bound.1,Vacuum.primitive_bound.2]

end HawkingRadiation.Precision.Harmonic
