import HawkingRadiation.ChargedAngularEuler

/-! # Euler growth across a charged or vacuum interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Angular
namespace Barrier

open Charged.Euler

/-- A common estimate with x = r−1+d. In the core the momentum and
frequency are divided by the constant lapse. In vacuum d = 1. -/
theorem propagate {u q : ℝ → ℝ} {a b d w : ℝ}
    (hw : 0 < w) (hab : a ≤ b) (hi : 8*w ≤ a-1+d) (ho : 8*w*(b-1+d) ≤ 1)
    (hu : 0 < u a) (hq : 0 ≤ q a)
    (hd : ∀ r ∈ Icc a b, ∃ D E : ℝ, 0 < D ∧ D ≤ (r-1+d)^2 ∧
      2-16*w^2*((r-1+d)^2+1/(r-1+d)^2) ≤ E ∧
      HasDerivAt u (q r/D) r ∧ HasDerivAt q (E*u r) r) :
    value u q d a ≤ 4*value u q d b ∧ 0 < u b ∧ 0 ≤ q b := by
  have hx (r : ℝ) (hr : r ∈ Icc a b) : 0 < r-1+d := by linarith [hr.1]
  have hb (r : ℝ) (hr : r ∈ Icc a b) :=
    bounds (hx r hr) (show 8*w ≤ r-1+d by linarith [hr.1])
      (le_trans (mul_le_mul_of_nonneg_left (by linarith [hr.2]) (by positivity)) ho) hw
  have hm : MonotoneOn u (Icc a b) ∧ MonotoneOn q (Icc a b) := by
    refine cooperative hab hu hq ?_
    intro r hr
    obtain ⟨D,E,hD,_,hE,du,dq⟩ := hd r hr
    exact ⟨1/D,E,by positivity,by linarith only [hE,(hb r hr).2.2],
      du.congr_deriv (by ring),dq⟩
  have h₀ := left_mem_Icc.mpr hab
  have h₁ := right_mem_Icc.mpr hab
  have hp (r : ℝ) (hr : r ∈ Icc a b) : 0 < u r ∧ 0 ≤ q r :=
    ⟨hu.trans_le (hm.1 h₀ hr hr.1),hq.trans (hm.2 h₀ hr hr.1)⟩
  have hs : MonotoneOn (score u q d w) (Icc a b) := by
    refine Transfer.mono_of_deriv (convex_Icc _ _) ?_
    intro r hr
    obtain ⟨_,_,hD,hD',hE,du,dq⟩ := hd r hr
    obtain ⟨h₁',h₂⟩ := hp r hr
    obtain ⟨h₃,h₄,_⟩ := hb r hr
    exact dscore (hx r hr) rfl ⟨by linarith,h₄⟩ h₁'.le h₂ du dq
      (div_le_div_of_nonneg_left h₂ hD hD') (mul_le_mul_of_nonneg_right hE h₁'.le)
  have hv (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ value u q d r := by
    have := hx r hr
    obtain ⟨_,_⟩ := hp r hr
    unfold value
    positivity
  have hh := hs h₀ h₁ hab
  unfold score at hh
  exact ⟨by linarith only [hh,mul_le_mul_of_nonneg_right (hb a h₀).1 (hv a h₀),
    mul_le_mul_of_nonneg_right (hb b h₁).2.1 (hv b h₁)],hp b h₁⟩

end Barrier
end HawkingRadiation.Matched
