import HawkingRadiation.PrecisionArcIntegral

/-! # The optical shift at the inner junction -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

theorem z_endpoint : z (1/4) ∈ Icc 0.5241680233001613 0.5241680233001622 := by
  have hh := z_close right
  rw [optical_end,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem x_endpoint : 2*x (1/4)-1 ∈ Icc 3.6907862615424335 3.6907862615424340 := by
  have hh : |x (1/4)-root.atC (1/4)| ≤ 1/10^16 := root_close meanA_interval right
  rw [root_end,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem bStar_interval : bStar ∈ Icc (-0.0024056936107100) (-0.0024056936106984) := by
  obtain ⟨hl,hu⟩ := z_endpoint
  obtain ⟨h₁,h₂⟩ := x_endpoint
  obtain ⟨hal,hau⟩ := AStar_interval
  obtain ⟨hml,hmu⟩ := muStar_interval
  have hx : 0 < 2*x (1/4)-1 := by linarith only [h₁]
  have ha := AStar_pos
  have hm := muStar_pos
  rw [shift_eval,mem_Icc]
  constructor
  · calc
      _ ≤ (0.5241680233001613:ℝ)/1.9165496219634235 -
            1/0.9820356580089375/3.6907862615424335 := by norm_num
      _ ≤ _ := by gcongr
  · calc
      _ ≤ (0.5241680233001622:ℝ)/1.9165496219634224 -
            1/0.9820356580089378/3.6907862615424340 := by gcongr
      _ ≤ _ := by norm_num

end HawkingRadiation.Precision.Harmonic
