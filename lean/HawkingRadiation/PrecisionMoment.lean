import HawkingRadiation.PrecisionVacuum
import HawkingRadiation.PrecisionInner
import HawkingRadiation.PrecisionArcShift

/-! # Certified radial moment of the optimizing metric -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

/-- Three pieces of the shell after subtracting the two divergent ends. -/
def estimate :=
  1+cPlus muStar+cMinus AStar+muStar^2*(arc (1/4)+23/24) -
    V (Stability.radius 0)/2-J (lead limitSpeed (Stability.radius (1/4)))

theorem moment_error : |ReferenceWave.harmonicMoment-estimate| ≤ 16/10^18 := by
  let C := 2+2*(cPlus muStar+cMinus AStar)+2*muStar^2*arc (1/4)-V (Stability.radius 0)
  have he := ((moment_limit.const_mul 2).sub (vacuum_limit.add inner_limit)).sub_const C
  have hh : |2*ReferenceWave.harmonicMoment -
      (23/12*muStar^2 + -2*J (lead limitSpeed (Stability.radius (1/4)))) - C| ≤
      32/10^18 := by
    refine le_of_tendsto he.abs ?_
    filter_upwards [vacuum,eventually_ge_atTop 1] with s h hs
    have h₀ : 0 < s := by linarith
    have hm := muStar_pos
    have h₁ := lead_positive (radius_pos left).le
    have h₂ := lead_positive (radius_pos right).le
    have a₁ := shell_add (one_div_pos.mpr h₀) h₁ h₂
    have a₂ := shell_add (one_div_pos.mpr h₀) h₂ h₀
    have a₃ := shell_unit hs
    have a₄ : 2*muStar^2*arc (1/4) = shell (lead limitSpeed (Stability.radius 0))
        (lead limitSpeed (Stability.radius (1/4))) := by
      rw [arc,mul_div_cancel₀ _ (by positivity)]
    unfold C
    rw [abs_le]
    constructor <;> linarith only [a₁,a₂,a₃,a₄,(abs_le.mp h).1,(abs_le.mp h).2]
  unfold C at hh
  rw [abs_le]
  unfold estimate
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2]

theorem estimate_interval : estimate ∈ Icc 10.6343090411529 10.6343090411543 := by
  obtain ⟨hl,hu⟩ := J_at_join bStar_interval AStar_interval (root_close meanA_interval right)
  obtain ⟨h₁,h₂⟩ := Vacuum.primitive_bound
  obtain ⟨h₃,h₄⟩ := arc_interval
  obtain ⟨hal,hau⟩ := AStar_interval
  obtain ⟨hml,hmu⟩ := muStar_interval
  have hm := muStar_pos
  have ha := AStar_pos
  have hp : 0 < arc (1/4) := by linarith only [h₃]
  unfold estimate cPlus cMinus
  constructor
  · calc
      _ ≤ 1+2*1.9165496219634224+4/0.9820356580089378+
          1.9165496219634224^2*(1.83943200031089+23/24) -
          75.20941814795522/2-(-29.05610044196276:ℝ) := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ 1+2*1.9165496219634235+4/0.9820356580089375+
          1.9165496219634235^2*(1.83943200031095+23/24) -
          75.20941814795519/2-(-29.05610044196372:ℝ) := by gcongr
      _ ≤ _ := by norm_num

theorem harmonicMoment_interval :
    ReferenceWave.harmonicMoment ∈ Icc 10.63430904115159 10.63430904115559 := by
  obtain ⟨hl,hu⟩ := estimate_interval
  have h := abs_le.mp moment_error
  constructor <;> linarith only [hl,hu,h.1,h.2]

end HawkingRadiation.Precision.Harmonic
