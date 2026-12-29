import HawkingRadiation.FixedEqualityStress
import HawkingRadiation.StabilityResidualSlope

/-! # Integrated pressure residual through all clipping regimes -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Exterior

open MeasureTheory

variable (e : Exterior) {l a b : ℝ}

theorem residual_continuous (hl : l ∈ Icc (59/100:ℝ) (63/100)) (ha : 1 < a) :
    ContinuousOn (e.residualPrimitive l) (Icc a b) := by
  have hu : Icc a b ⊆ Ici (1:ℝ) := fun _ hx => ha.le.trans hx.1
  have hw : ContinuousOn e.W (Icc a b) :=
    fun _ hx => (e.dW (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have ht : ContinuousOn e.T (Icc a b) :=
    (e.cA.mono hu).mul (hw.sub (e.continuous_Z.mono hu))
  have hf : ContinuousOn (e.F l) (Icc a b) := by
    have hh := (e.score_continuous hl ha.le b).comp
      (continuousOn_id.prodMk (continuousOn_const (c:=(1:ℝ))))
      (show MapsTo (fun r : ℝ => (r,1)) (Icc a b) (Icc a b ×ˢ Icc (0:ℝ) 1) from
        fun _ hx => ⟨hx,zero_le_one,le_rfl⟩)
    simpa only [Function.comp_def,one_mul,id_eq] using! hh
  exact ht.add (continuousOn_const.mul hf)

/-- The integrated defect of tangential pressure relative to saturation
is controlled by the boundary residuals and the increase of the score. -/
theorem pressure_residual (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (ha : 1 < a) (hab : a ≤ b) (hb : b ≤ 6) (hA : 1/2 ≤ e.A a) :
    (∫ r in Icc a b, e.V r) ≤ e.T b - e.T a + 1000000*(e.F l b-e.F l a) := by
  have hd (r : ℝ) (hr : r ∈ Icc a b) := e.residual_deriv hl (ha.trans_le hr.1)
    (hr.2.trans hb) (hA.trans (e.lapse_mono ha.le (ha.le.trans hr.1) hr.1))
  choose d hd hv using hd
  let u (r : ℝ) := if hr : r ∈ Icc a b then d r hr else 0
  have hu (r : ℝ) (hr : r ∈ Ioo a b) :
      HasDerivWithinAt (e.residualPrimitive l) (u r) (Ioi r) r := by
    simp only [u,dite_eq_left (Ioo_subset_Icc_self hr)]
    exact hd r (Ioo_subset_Icc_self hr)
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab]
  have hi : (∫ r in a..b, e.V r) ≤ e.residualPrimitive l b-e.residualPrimitive l a := by
    refine intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab
      (e.residual_continuous hl ha) hu (e.residual_integrable ha hab) ?_
    intro r hr
    simp only [u,dite_eq_left (Ioo_subset_Icc_self hr)]
    exact hv _ _
  unfold residualPrimitive at hi
  linarith only [hi]

end HawkingRadiation.Exterior
