import HawkingRadiation.SignKernel

/-! # A small integrable envelope for the optical perturbation -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open Real

variable {r : ℝ}

def spike (r : ℝ) : ℝ := (5/10000)/(r-1+1/10000)^2
def envelope (r : ℝ) : ℝ := spike r + 3*decay r

theorem spike_pos (hr : 1 < r) : 0 < spike r := by
  have hp := sub_pos.mpr hr
  unfold spike
  positivity

theorem tangent_refined (hr : 1 < r) : |tangent r| ≤ spike r + 3/r := by
  have hp := zero_lt_one.trans hr
  have hw := sub_pos.mpr hr
  have hz : 0 < r-1+1/10000 := by positivity
  rw [tangent,schwarzschild_tangent hr radius_gt]
  unfold radius
  split
  next h =>
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [abs_one,spike,le_div_iff₀ (by positivity)]
    nlinarith only [sq_le_sq₀ hz.le (by norm_num : (0:ℝ) ≤ 2/10000) |>.mpr
      (show r-1+1/10000 ≤ 2/10000 by linarith)]
  next h =>
    have hh := le_of_not_gt h
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 10001/10000-1)]
    refine (mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num :
      (0:ℝ) ≤ 10001/10000-1)).trans ?_
    rw [abs_of_pos (by positivity : 0 < (1+4*((10001:ℝ)/10000-1))/(r-1)^2),
      abs_of_pos (by positivity : 0 < 2/(r-1)),mul_add]
    refine add_le_add ?_ ?_
    · rw [← mul_div_assoc,spike,div_le_div_iff₀ (by positivity) (by positivity)]
      have hs := pow_le_pow_left₀ hz.le (show r-1+1/10000 ≤ 2*(r-1) by linarith) 2
      linarith only [hs,sq_nonneg (r-1)]
    rw [← mul_div_assoc,div_le_div_iff₀ hw hp]
    linarith

theorem tangent_envelope (hr : 1 < r) : |tangent r|/√r ≤ envelope r := by
  refine (div_le_div_of_nonneg_right (tangent_refined hr) (sqrt_nonneg r)).trans ?_
  rw [add_div,envelope,decay]
  refine add_le_add (div_le_self (spike_pos hr).le (one_le_sqrt.mpr hr.le)) ?_
  exact le_of_eq (by ring)

theorem spike_integral : IntegrableOn spike (Ioi 1) ∧ (∫ x in Ioi 1, spike x) = 5 := by
  let A (x : ℝ) := -(5/10000) / (x-1+1/10000)
  have hd {x : ℝ} (hx : 1 ≤ x) : HasDerivAt A (spike x) x := by
    refine ((hasDerivAt_const _ (-(5/10000):ℝ)).fun_div
      (((hasDerivAt_id' x).sub_const 1).add_const (1/10000)) (by linarith)).congr_deriv ?_
    unfold spike
    ring
  have hz : Tendsto A atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ (1/10000) (tendsto_atTop_add_const_right _ (-1) tendsto_id))
  have hc := (hd (x := 1) le_rfl).continuousAt.continuousWithinAt (s := Ici 1)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc (g' := spike)
    (fun _ hx => hd (le_of_lt hx)) (fun _ hx => (spike_pos hx).le) hz
  refine ⟨hi,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc (fun _ hx => hd (le_of_lt hx)) hi hz]
  norm_num [A]

theorem envelope_integrable : IntegrableOn envelope (Ioi 1) :=
  spike_integral.1.add ((decay_integrable zero_lt_one).const_mul 3)

theorem envelope_integral : (∫ r in Ioi 1, envelope r) = 11 := by
  unfold envelope
  rw [integral_add spike_integral.1 ((decay_integrable zero_lt_one).const_mul 3),
      spike_integral.2,integral_const_mul,decay_integral]
  norm_num

end HawkingRadiation.Response.Endpoint
