import HawkingRadiation.PrecisionJoins
import HawkingRadiation.PrecisionSlope
import HawkingRadiation.PrecisionArcChecks

/-! # Propagation of the two exponential factors -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

variable {c : ℝ}

theorem prod_bound {a b u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a*b| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem log_residual {p d t h : ℝ} (hp : 0.8 ≤ p)
    (hd : |d-t*p| ≤ 1/10^22) (ht : |h-8*t| ≤ 4/10^16) :
    |h-8*d/p| ≤ 41/10^17 := by
  have hh : 0 < p := by linarith
  rw [show h-8*d/p = (h-8*t)-8*(d-t*p)/p by field_simp; ring]
  refine (abs_sub _ _).trans ((add_le_add ht ?_).trans (show (4:ℝ)/10^16 + 1/10^18 ≤
    41/10^17 by norm_num))
  rw [abs_div,abs_of_pos hh,div_le_iff₀ hh,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<8)]
  linarith only [hd,hp]

private theorem exp_accuracy {y p : ℝ} (hp : p ∈ Icc 0.8 1.2)
    (h : |y-log p| ≤ 0+(41/10^17)/4) : |exp y-p| ≤ 3/10^16 := by
  have h₀ : 0 < p := by linarith [hp.1]
  have hb := abs_exp_sub_one_le (h.trans (by norm_num))
  rw [show exp y - p = (exp (y-log p)-1)*p by
    rw [exp_sub,exp_log h₀,sub_mul,div_mul_cancel₀ _ h₀.ne',one_mul]]
  rw [abs_mul,abs_of_pos h₀]
  exact (mul_le_mul (hb.trans (mul_le_mul_of_nonneg_left h (by norm_num)))
    hp.2 h₀.le (by norm_num)).trans (by norm_num)

theorem red_close (hc : c ∈ segment) : |exp (Z c)-red.atC c| ≤ 3/10^16 := by
  have hr := red_range hc
  refine exp_accuracy (by constructor <;> linarith [hr.1,hr.2]) ?_
  refine primitive_error (F:=fun u => Z u-log (red.atC u)) hc (by norm_num) ?_ ?_
  · simp [Z,T,red_start]
  intro u hu
  have hr₀ : 0.8 ≤ red.atC u := by linarith [(red_range hu).1]
  have hp : 0 < red.atC u := by linarith
  have hd := ((Support.hasDerivAt_G lStar_mem hu).fun_sub
    (hasDerivAt_T lStar_mem hu)).fun_sub ((red.deriv_atC u).log hp.ne')
  refine ⟨_,hd,log_residual hr₀ (red_res hu) ?_⟩
  have h₁ := abs_le.mp (g_close meanA_interval hu)
  have h₂ := abs_le.mp (n_close meanA_interval hu)
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem area_close (hc : c ∈ segment) : |exp (4*T c)-area.atC c| ≤ 3/10^16 := by
  refine exp_accuracy (area_range hc) ?_
  refine primitive_error (F:=fun u => 4*T u-log (area.atC u)) hc (by norm_num) ?_ ?_
  · simp [T,area_start]
  intro u hu
  have hp : 0 < area.atC u := by linarith [(area_range hu).1]
  have hd := ((hasDerivAt_T lStar_mem hu).const_mul 4).fun_sub
    ((area.deriv_atC u).log hp.ne')
  refine ⟨_,hd,log_residual (area_range hu).1 (area_res hu) ?_⟩
  have hh := abs_le.mp (n_close meanA_interval hu)
  rw [abs_le]
  constructor <;> linarith only [hh.1,hh.2]

end HawkingRadiation.Precision.Harmonic
