import HawkingRadiation.PrecisionInnerPrimitive
import HawkingRadiation.PrecisionInnerInputs

/-! # Enclosure of the core contribution to the finite harmonic moment -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

lemma J_exact :
    let d := x (1/4)*2-1
    let L := log (AStar*d)
    J (lead limitSpeed (Stability.radius (1/4))) =
      bStar^2/2 - Core.C d L/AStar^2 + Core.D d L/AStar*(-bStar) := by
  let d := x (1/4)*2-1
  have hd : 0 < d := by unfold d; linarith [(x_mem right).1]
  have ha := AStar_pos
  rw [inner_lead (radius_pos right).le le_rfl,xR]
  change J (1/AStar/d+bStar) = bStar^2/2 - Core.C d (log (AStar*d))/AStar^2 +
    Core.D d (log (AStar*d))/AStar*(-bStar)
  simp only [J,add_sub_cancel_right,bMinus,cMinus,Core.C,Core.D]
  rw [show 1/AStar/d = (AStar*d)⁻¹ by rw [div_div,one_div],log_inv]
  field_simp
  ring

theorem J_at_join (hb : bStar ∈ Icc (-0.0024056936107100) (-0.0024056936106984))
    (hA : AStar ∈ Icc 0.9820356580089375 0.9820356580089378)
    (hx : |x (1/4)-root.atC (1/4)| ≤ 1/10^16) :
    J (lead limitSpeed (Stability.radius (1/4))) ∈
      Icc (-29.05610044196372) (-29.05610044196276) := by
  rw [Core.root_right,abs_le] at hx
  have hd : x (1/4)*2-1 ∈ Icc 3.69078626154243353 3.69078626154243394 :=
    ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  obtain ⟨hc,he⟩ := Core.bounds hA hd
  have h₀ : 0 ≤ -bStar := by linarith [hb.2]
  have h₁ := pow_le_pow_left₀ (by norm_num) (neg_le_neg hb.2) 2
  have h₂ := pow_le_pow_left₀ h₀ (neg_le_neg hb.1) 2
  have h₃ := mul_le_mul he.1 (neg_le_neg hb.2) (by norm_num) (by linarith [he.1])
  have h₄ := mul_le_mul he.2 (neg_le_neg hb.1) h₀ (by norm_num)
  rw [J_exact]
  exact ⟨by linarith only [hc.2,h₁,h₃],by linarith only [hc.1,h₂,h₄]⟩

end HawkingRadiation.Precision.Harmonic
