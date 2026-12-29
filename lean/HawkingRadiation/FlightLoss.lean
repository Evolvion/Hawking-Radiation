import HawkingRadiation.Adjoint
import HawkingRadiation.Flight
import HawkingRadiation.TransferDyadic

/-! # Optical flight detected by the transmitted wave

The deficit of the backward row against free rotation gives a
deterministic bound on an integral of the phase. This estimate does
not require a short optical path or any uniform lower speed bound in
the region between the horizon and the wall.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {e : Exterior} {k t r x y ρ : ℝ} {Q : Solution (thermal e t) k (Ioi t)}

namespace Incoming

private def overlap (Q : Solution (thermal e t) k (Ioi t)) (ρ r : ℝ) :=
  Q.rowA (t*ρ) (t*r) * cos (k*e.flight t ρ r) +
  Q.rowB (t*ρ) (t*r) * sin (k*e.flight t ρ r)

private def budget (Q : Solution (thermal e t) k (Ioi t)) (ρ r : ℝ) :=
  r^2 * (1 - overlap Q ρ r) + 2*ρ^2 * Q.rowEnergy (t*ρ) (t*r)

private theorem doverlap (Q : Solution (thermal e t) k (Ioi t))
    (ht : 0 < t) (hρ : 1 < ρ) (hr : 1 < r) :
    HasDerivAt (overlap Q ρ) (2*Q.rowB (t*ρ) (t*r)*sin (k*e.flight t ρ r)/r) r := by
  have hm := lt_mul_of_one_lt_right ht hr
  have hr₀ := zero_lt_one.trans hr
  have hg := (e.speed_bounds hr).1
  have hd := (hasDerivAt_id' r).const_mul t
  have hf := (e.dflight (t := t) hρ hr).const_mul k
  apply ((((Q.drowA (t*ρ) hm).comp r hd).fun_mul hf.cos).fun_add
    (((Q.drowB (t*ρ) ht hm).comp r hd).fun_mul hf.sin)).congr_deriv
  simp only [Function.comp_apply, thermal, mul_div_cancel_left₀ _ ht.ne']
  field_simp
  ring

private def derivative (Q : Solution (thermal e t) k (Ioi t)) (ρ r : ℝ) :=
  2*r*(1-overlap Q ρ r) - 2*r*Q.rowB (t*ρ) (t*r)*sin (k*e.flight t ρ r) +
  8*ρ^2*Q.rowB (t*ρ) (t*r)^2/r

private theorem dbudget (Q : Solution (thermal e t) k (Ioi t))
    (ht : 0 < t) (hρ : 1 < ρ) (hr : 1 < r) :
    HasDerivAt (budget Q ρ) (derivative Q ρ r) r := by
  have hm := lt_mul_of_one_lt_right ht hr
  have hr₀ := zero_lt_one.trans hr
  apply ((((hasDerivAt_id' r).fun_pow 2).fun_mul
    ((doverlap Q ht hρ hr).const_sub 1)).fun_add
    (((Q.drowEnergy (t*ρ) ht hm).comp r ((hasDerivAt_id' r).const_mul t)).const_mul
      (2*ρ^2))).congr_deriv
  simp only [derivative, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  field_simp
  ring

private theorem trig {a b θ : ℝ} (h : a^2+b^2 ≤ 1) :
    0 ≤ 1 - (a*cos θ + b*sin θ) ∧
    sin θ^2/2 ≤ 2*(1 - (a*cos θ + b*sin θ)) - 2*b*sin θ + 8*b^2 := by
  constructor
  · linarith [sq_nonneg (a-cos θ), sq_nonneg (b-sin θ), sin_sq_add_cos_sq θ]
  · linarith [sq_nonneg (a-cos θ), sq_nonneg (4*b-sin θ), sin_sq_add_cos_sq θ, sq_nonneg b]

private theorem budget_bounds (hi : Incoming Q) (ht : 0 < t) (hr : r ∈ Ioc 1 ρ) :
    2*ρ^2 * Complex.normSq (Q.field (t*ρ)) ≤ budget Q ρ r ∧
    sin (k*e.flight t ρ r)^2 / 2 ≤ derivative Q ρ r := by
  have hr₀ := zero_lt_one.trans hr.1
  have ha := lt_mul_of_one_lt_right ht (hr.1.trans_le hr.2)
  have he := hi.row_bounds ht ha (r := t*r)
    ⟨lt_mul_of_one_lt_right ht hr.1, mul_le_mul_of_nonneg_left hr.2 ht.le⟩
  have hu := trig (θ := k*e.flight t ρ r) (show Q.rowA (t*ρ) (t*r)^2 +
    Q.rowB (t*ρ) (t*r)^2 ≤ 1 from he.2)
  constructor
  · exact (mul_le_mul_of_nonneg_left he.1 (by positivity : 0 ≤ 2*ρ^2)).trans
      (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) hu.1))
  · have hb := mul_le_mul_of_nonneg_left hu.2 hr₀.le
    have hc := mul_le_mul_of_nonneg_right hr.1.le (sq_nonneg (sin (k*e.flight t ρ r)))
    have hd := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr₀.le hr.2 2)
      (sq_nonneg (Q.rowB (t*ρ) (t*r)))
    have hf := (le_div_iff₀ hr₀).mpr (show (8*r*Q.rowB (t*ρ) (t*r)^2)*r ≤
      8*ρ^2*Q.rowB (t*ρ) (t*r)^2 by linarith only [hd])
    unfold derivative overlap
    linarith only [hb,hc,hf]


/-- The factor ρ² is allowed to grow, provided tρ² tends to zero. -/
theorem flight_loss (hi : Incoming Q) (ht : 0 < t) (hx : 1 < x) (hxy : x ≤ y) (hy : y ≤ ρ) :
    (∫ r in x..y, sin (k*e.flight t ρ r)^2) ≤
      4*ρ^2 * (1 - Complex.normSq (Q.field (t*ρ))) := by
  have hxρ := hxy.trans hy
  have hρ := hx.trans_le hxρ
  have ha := lt_mul_of_one_lt_right ht hρ
  have hc : ContinuousOn (fun r => sin (k*e.flight t ρ r)^2) (Icc x ρ) := by
    have hf := (e.flight_continuous t hρ).mono
      (show Icc x ρ ⊆ Ioi 1 from fun _ hr => hx.trans_le hr.1)
    fun_prop
  have hb : ContinuousOn (derivative Q ρ) (Icc x ρ) := by
    have hr (r : ℝ) (hr : r ∈ Icc x ρ) : r ≠ 0 := (zero_lt_one.trans (hx.trans_le hr.1)).ne'
    have h₁ : ContinuousOn (overlap Q ρ) (Icc x ρ) := fun r h =>
      (doverlap Q ht hρ (hx.trans_le h.1)).continuousAt.continuousWithinAt
    have h₂ : ContinuousOn (fun r => Q.rowB (t*ρ) (t*r)) (Icc x ρ) := fun r h =>
      ((Q.drowB (t*ρ) ht (lt_mul_of_one_lt_right ht (hx.trans_le h.1))).comp r
        ((hasDerivAt_id' r).const_mul t)).continuousAt.continuousWithinAt
    have h₃ := (e.flight_continuous t hρ).mono
      (show Icc x ρ ⊆ Ioi 1 from fun _ hr => hx.trans_le hr.1)
    unfold derivative
    fun_prop (disch := solve_by_elim)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hxρ
    (f := budget Q ρ) (fun _ hr =>
      (dbudget Q ht hρ (hx.trans_le hr.1)).continuousAt.continuousWithinAt)
    (fun _ hr => dbudget Q ht hρ (hx.trans hr.1)) (hb.intervalIntegrable_of_Icc hxρ (μ := volume))
  have hl := intervalIntegral.integral_mono_on hxρ
    ((hc.div_const 2).intervalIntegrable_of_Icc hxρ (μ := volume))
    (hb.intervalIntegrable_of_Icc hxρ) (fun _ hr =>
      (budget_bounds hi ht ⟨hx.trans_le hr.1, hr.2⟩).2)
  rw [he, intervalIntegral.integral_div] at hl
  have hz : budget Q ρ ρ = 2*ρ^2 := by
    simp [budget, overlap, Solution.rowEnergy, (hi.row_at_wall ht ha).1, (hi.row_at_wall ht ha).2]
  have hi' := intervalIntegral.integral_nonneg (μ := volume) hy
    (f := fun r => sin (k*e.flight t ρ r)^2) (fun _ _ => sq_nonneg _)
  have ht' := intervalIntegral.integral_add_adjacent_intervals
    ((hc.mono (Icc_subset_Icc_right hy)).intervalIntegrable_of_Icc hxy)
    ((hc.mono (Icc_subset_Icc_left hxy)).intervalIntegrable_of_Icc hy) (μ := volume)
  linarith only [hi', hl, ht', hz, (budget_bounds hi ht ⟨hx, hxρ⟩).1]

end Incoming
end HawkingRadiation.Transfer
