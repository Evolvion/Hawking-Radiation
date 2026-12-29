import HawkingRadiation.TransitionRealizeFields
import HawkingRadiation.ExteriorClass

/-! # Smooth charged exterior at the prescribed temperature -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response.Realize.Direction.Small

variable {p : Direction} {ε r : ℝ} (h : p.Small ε)
include h

theorem smooth_metric : ContDiffOn ℝ ∞ (p.metric ε) (Ioi 0) :=
  (p.smooth_N ε).div (contDiffOn_id.mul ((p.smooth_A ε).pow 2))
    (fun s hs => (mul_pos (mem_Ioi.mp hs) (sq_pos_of_pos (h.A_pos s))).ne')

theorem smooth_Q : ContDiffOn ℝ ∞ (p.Q ε) (Ioi 0) :=
  (p.smooth_Z ε).div ((contDiffOn_id.pow 2).mul (p.smooth_A ε))
    (fun s hs => (mul_pos (sq_pos_of_pos (mem_Ioi.mp hs)) (h.A_pos s)).ne')

theorem smooth_U : ContDiffOn ℝ ∞ (p.U ε) (Ioi 0) :=
  (contDiffOn_id.mul (contDiffOn_const.mul p.smooth_c.contDiffOn)).div
    (p.smooth_A ε) (fun s _ => (h.A_pos s).ne')

theorem smooth_effective : ContDiffOn ℝ ∞ (p.effective ε) (Ioi 0) :=
  p.smooth_d.contDiffOn.add ((contDiffOn_const.mul (h.smooth_metric.sub
    (p.smooth_lower ε))).mul p.smooth_c.contDiffOn)

theorem smooth_V : ContDiffOn ℝ ∞ (p.V ε) (Ioi 0) :=
  (contDiffOn_id.mul (contDiffOn_const.mul h.smooth_effective)).div
    (p.smooth_A ε) (fun s _ => (h.A_pos s).ne')

theorem smooth_E : ContDiffOn ℝ ∞ (p.E ε) (Ioi 0) :=
  (h.smooth_Q.div_const 2).add (h.smooth_metric.mul h.smooth_U)

theorem smooth_P : ContDiffOn ℝ ∞ (p.P ε) (Ioi 0) := h.smooth_Q.neg.div_const 2

theorem smooth_S : ContDiffOn ℝ ∞ (p.S ε) (Ioi 0) := h.smooth_E.sub (h.smooth_V.div_const 2)

def exterior : Exterior where
  f := p.metric ε
  A := p.A ε
  E := p.E ε
  P := p.P ε
  S := p.S ε
  cf := h.smooth_metric.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cA := (p.smooth_A ε).continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cP := h.smooth_P.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  horizon := p.metric_left ε
  regular := by rw [P,E,p.metric_left]; ring
  nondegenerate := h.nondegenerate
  f_pos := fun {_} hr => h.metric_pos hr
  A_pos := fun {r} _ => h.A_pos r
  normalized := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop p.b] with r hr
    exact (p.A_right ε hr).symm
  radial := fun {_} hr => (h.dec hr).1
  tangential := fun {_} hr => (h.dec hr).2
  df := fun {_} hr => h.metric_deriv hr
  dA := fun {_} hr => h.lapse_deriv hr
  dP := fun {_} hr => h.pressure_deriv hr

theorem smooth : Layer.Smooth h.exterior :=
  ⟨h.smooth_metric,p.smooth_A ε,h.smooth_E,h.smooth_P,h.smooth_S⟩

theorem radial_eq (hr : 1 ≤ r) : radial h.exterior r = ε*p.c r := by
  rw [radial,Exterior.U]
  change p.A ε r * ((p.E ε r+p.P ε r)/p.metric ε r) / r = ε*p.c r
  rcases hr.eq_or_lt with rfl|hr
  · have hc := (p.support 1 (fun hh => p.start.not_ge hh.1)).1
    rw [p.metric_left,hc]
    simp
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  rw [h.control hr,U]
  field_simp

theorem tangential_eq (hr : 1 ≤ r) :
    tangential h.exterior r = ε*p.effective ε r := by
  have hp := zero_lt_one.trans_le hr
  have ha := h.A_pos r
  rw [tangential,Exterior.V]
  change p.A ε r * (2*(p.E ε r - p.S ε r))/r = ε*p.effective ε r
  rw [S,V]
  field_simp
  ring

theorem localized : Localized h.exterior p.a p.b := by
  refine ⟨p.start,p.order,?_,?_,?_⟩
  · exact ((continuousOn_const (c := ε)).mul p.smooth_c.continuous.continuousOn).congr
      (fun _ hs => h.radial_eq hs)
  · exact ((continuousOn_const (c := ε)).mul
      (h.smooth_effective.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one))).congr
      (fun _ hs => h.tangential_eq hs)
  intro s hs hs'
  obtain ⟨hc,hd⟩ := p.support s hs'
  simp [h.radial_eq hs,h.tangential_eq hs,effective,hc,hd]

theorem mass_deriv (hr : p.b < r) :
    HasDerivAt h.exterior.M (p.Z ε p.b / r^2) r := by
  refine (h.exterior.dM (p.outer.trans hr)).congr_deriv ?_
  change 2*p.E ε r = p.Z ε p.b / r^2
  rw [E,Q,U,p.c_right hr,p.A_right ε hr.le,p.Z_right ε hr.le]
  ring

theorem finite_mass : h.exterior.finiteMass := by
  let L (s : ℝ) := h.exterior.M s + p.Z ε p.b / s
  have hd (s : ℝ) (hs : s ∈ Ioi p.b) : HasDerivAt L 0 s := by
    have hp := p.b_pos.trans hs
    refine ((h.mass_deriv hs).fun_add ((hasDerivAt_const s (p.Z ε p.b)).fun_div
      (hasDerivAt_id' s) hp.ne')).congr_deriv ?_
    ring
  have hl : Tendsto (fun s : ℝ => p.Z ε p.b/s) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv,mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (p.Z ε p.b)
  refine ⟨L (p.b+1),?_⟩
  have he := (tendsto_const_nhds (x := L (p.b+1))).sub hl
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop p.b] with s hs
  rw [Transfer.constant_of_deriv (convex_Ioi _) hd
    (show p.b+1 ∈ Ioi p.b from mem_Ioi.mpr (by linarith)) hs]
  simp [L]

end HawkingRadiation.Response.Realize.Direction.Small
