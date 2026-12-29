import HawkingRadiation.FiniteLayerExteriorRegularity

/-! # The finite lapse layer as a smooth Einstein exterior

Here the tangential pressure saturates the upper energy inequality.
The radial pressure is nonpositive, and E + P = H A' / A.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data.Solves

variable {p : Data} {B : ℝ → ℝ} {r : ℝ}

private def layerPressure (B : ℝ → ℝ) (r : ℝ) := -B r/(2*r^2)

private def layerEnergy (p : Data) (B : ℝ → ℝ) (r : ℝ) :=
  -layerPressure B r + p.H B r*deriv p.A r/p.A r

variable (h : p.Solves B)
include h

private theorem layer_metric_smooth :
    ContDiffOn ℝ ∞ (fun r => p.H B r/r) (Ioi 0) :=
  h.layer_H_smooth.div contDiffOn_id (fun _ hx => (mem_Ioi.mp hx).ne')

private theorem layer_pressure_smooth :
    ContDiffOn ℝ ∞ (layerPressure B) (Ioi 0) :=
  h.layer_B_smooth.neg.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
    (fun _ hx => mul_ne_zero (by norm_num) (sq_pos_of_pos (mem_Ioi.mp hx)).ne')

private theorem layer_energy_smooth :
    ContDiffOn ℝ ∞ (layerEnergy p B) (Ioi 0) :=
  h.layer_pressure_smooth.neg.add
    ((h.layer_H_smooth.mul p.deriv_smooth.contDiffOn).div p.smooth.contDiffOn
      (fun _ _ => (p.A_pos _).ne'))

private theorem layer_radial (hr : 1 ≤ r) :
    |layerPressure B r| ≤ layerEnergy p B r := by
  have hh : 0 ≤ p.H B r := by
    rcases hr.eq_or_lt with he|hl
    · rw [← he,layer_H_one]
    exact (h.layer_H_pos hl).le
  have hp : layerPressure B r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.bounds _ hr).1) (by positivity)
  rw [layerEnergy,abs_of_nonpos hp]
  exact le_add_of_nonneg_right
    (div_nonneg (mul_nonneg hh (p.dA_nonneg _)) (p.A_pos _).le)

private theorem layer_df (hr : 1 < r) :
    HasDerivAt (fun x => p.H B x/x) ((1-p.H B r/r-2*layerEnergy p B r)/r) r := by
  have hx := zero_lt_one.trans hr
  have ha := p.A_pos r
  refine ((h.layer_dH hx).fun_div (hasDerivAt_id' r) hx.ne').congr_deriv ?_
  unfold layerEnergy layerPressure
  field_simp
  ring

private theorem layer_dA (hr : 1 < r) :
    HasDerivAt p.A (p.A r*((layerEnergy p B r+layerPressure B r)/(p.H B r/r))/r) r := by
  have hx := zero_lt_one.trans hr
  have ha := p.A_pos r
  have hh := h.layer_H_pos hr
  refine (p.dA r).congr_deriv ?_
  unfold layerEnergy
  field_simp
  ring

private theorem layer_dP (hr : 1 < r) :
    HasDerivAt (layerPressure B)
      ((2*layerEnergy p B r - ((layerEnergy p B r+layerPressure B r)/(p.H B r/r))*
        (1-p.H B r/r+2*layerPressure B r)/2)/r) r := by
  have hx := zero_lt_one.trans hr
  have ha := p.A_pos r
  have hh := h.layer_H_pos hr
  refine ((h.layer_dB hx).neg.fun_div
    (((hasDerivAt_id' r).fun_pow 2).const_mul 2) (by positivity)).congr_deriv ?_
  simp only [layerEnergy,layerPressure,Pi.neg_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  ring

private theorem layer_pressure_one : layerPressure B 1 = -p.q/2 := by
  rw [layerPressure,h.layer_B_one,one_pow,mul_one]

/-- The actual smooth exterior from any solution of the two quadratures. -/
def exterior : Exterior where
  f := fun r => p.H B r/r
  A := p.A
  E := layerEnergy p B
  P := layerPressure B
  S := layerEnergy p B
  cf := h.layer_metric_smooth.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  cA := p.smooth.continuous.continuousOn
  cP := h.layer_pressure_smooth.continuousOn.mono (Ici_subset_Ioi.mpr zero_lt_one)
  horizon := by rw [layer_H_one,zero_div]
  regular := by rw [layerEnergy,layer_H_one,zero_mul,zero_div,add_zero,neg_neg]
  nondegenerate := by rw [h.layer_pressure_one]; linarith only [p.q_lt]
  f_pos := fun hr => div_pos (h.layer_H_pos hr) (zero_lt_one.trans hr)
  A_pos := fun _ => p.A_pos _
  normalized := tendsto_const_nhds.congr'
    ((eventually_ge_atTop p.R).mono fun _ hr => (p.right _ hr).symm)
  radial := fun hr => h.layer_radial hr
  tangential := fun hr => (abs_of_nonneg ((abs_nonneg _).trans (h.layer_radial hr))).le
  df := fun hr => h.layer_df hr
  dA := fun hr => h.layer_dA hr
  dP := fun hr => h.layer_dP hr

theorem smooth : Layer.Smooth h.exterior :=
  ⟨h.layer_metric_smooth,p.smooth.contDiffOn,h.layer_energy_smooth,
    h.layer_pressure_smooth,h.layer_energy_smooth⟩

theorem temperature : h.exterior.τ = p.temp := by
  change p.A 1*(1+2*layerPressure B 1) = p.temp
  rw [p.A_one,h.layer_pressure_one,Data.temp]
  ring

theorem fields (r : ℝ) :
    h.exterior.f r = p.H B r/r ∧ h.exterior.A r = p.A r ∧
    h.exterior.P r = -B r/(2*r^2) ∧
    h.exterior.E r = -h.exterior.P r + p.H B r*deriv p.A r/p.A r ∧
    h.exterior.S r = h.exterior.E r :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

end HawkingRadiation.FiniteLayer.Data.Solves
