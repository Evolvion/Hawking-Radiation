import HawkingRadiation.FiniteLayerData

/-! # Reduction of the finite layer equations to a compact interval

The charge update is continuous on the layer and constant on both
extensions. Only the values of the input on the interval from the
horizon to the outer edge enter the fixed point problem.
-/

open Filter Set Real MeasureTheory
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data.Fixed

variable {p : Data} {B C : ℝ → ℝ} {r : ℝ}

def massSource (p : Data) (B : ℝ → ℝ) (r : ℝ) :=
  p.A r ^ 2 * (1-B r/r^2)

def chargeSource (p : Data) (B : ℝ → ℝ) (r : ℝ) :=
  (r^2-5*r*p.H B r)*deriv p.A r

theorem mass_cont (p : Data) (hB : Continuous B) (r : ℝ) :
    ContinuousOn (massSource p B) (Icc 1 r) := by
  have hn (x : ℝ) (hx : x ∈ Icc 1 r) : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
  exact (p.smooth.continuous.continuousOn.pow 2).mul
    (continuousOn_const.sub (hB.continuousOn.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero 2 (hn x hx))))

theorem mass_int (p : Data) (hB : Continuous B) (hr : 1 ≤ r) :
    IntervalIntegrable (massSource p B) volume 1 r :=
  (mass_cont p hB r).intervalIntegrable_of_Icc hr

theorem H_cont (p : Data) (hB : Continuous B) (hr : 1 ≤ r) :
    ContinuousOn (p.H B) (Icc 1 r) := by
  have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 1) (b := r) (f := massSource p B)
    (by rw [uIcc_of_le hr]; exact (mass_cont p hB r).integrableOn_Icc)
  rw [uIcc_of_le hr] at hh
  exact hh.div (p.smooth.continuous.continuousOn.pow 2)
    (fun x _ => (sq_pos_of_pos (p.A_pos x)).ne')

theorem charge_cont (p : Data) (hB : Continuous B) (hr : 1 ≤ r) :
    ContinuousOn (chargeSource p B) (Icc 1 r) := by
  have hh := H_cont p hB hr
  have ha := p.deriv_smooth.continuous
  unfold chargeSource
  fun_prop

theorem charge_int (p : Data) (hB : Continuous B) (hr : 1 ≤ r) :
    IntervalIntegrable (chargeSource p B) volume 1 r :=
  (charge_cont p hB hr).intervalIntegrable_of_Icc hr

theorem update_cont (p : Data) (hB : Continuous B) :
    ContinuousOn (p.update B) (Icc 1 p.R) := by
  have hr := p.R_gt.le
  have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := 1) (b := p.R) (f := chargeSource p B)
    (by rw [uIcc_of_le hr]; exact (charge_cont p hB hr).integrableOn_Icc)
  rw [uIcc_of_le hr] at hh
  exact (continuousOn_const.add hh).div p.smooth.continuous.continuousOn
    (fun x _ => (p.A_pos x).ne')

theorem update_before (p : Data) (B : ℝ → ℝ) (hr : r ≤ 1) :
    p.update B r = p.update B 1 := by
  have he : (∫ x in (1:ℝ)..r, chargeSource p B x) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr (g := fun _ => 0) ?_)
      intervalIntegral.integral_zero
    rw [uIcc_of_ge hr]
    intro x hx
    rw [chargeSource,p.dA_left (hx.2.trans_lt p.lo_gt),mul_zero]
  unfold update
  rw [p.left _ (hr.trans p.lo_gt.le),p.A_one,intervalIntegral.integral_same]
  exact congrArg (fun z => (p.a*p.q+z)/p.a) he

theorem update_after (p : Data) (hB : Continuous B) (hr : p.R ≤ r) :
    p.update B r = p.update B p.R := by
  have he : (∫ x in p.R..r, chargeSource p B x) = 0 := by
    refine Eq.trans (intervalIntegral.integral_congr_uIoo (g := fun _ => 0) ?_)
      intervalIntegral.integral_zero
    rw [uIoo_of_le hr]
    intro x hx
    rw [chargeSource,p.dA_right hx.1,mul_zero]
  have hi : IntervalIntegrable (chargeSource p B) volume p.R r :=
    ((charge_cont p hB (p.R_gt.le.trans hr)).mono
    (Icc_subset_Icc_left p.R_gt.le)).intervalIntegrable_of_Icc hr
  have hh := intervalIntegral.integral_add_adjacent_intervals (charge_int p hB p.R_gt.le) hi
  rw [he,add_zero] at hh
  unfold update
  rw [p.right _ hr,p.right _ le_rfl]
  exact congrArg (fun z => (p.a*p.q+z)/1) hh.symm

theorem update_project (p : Data) (hB : Continuous B) (r : ℝ) :
    p.update B r = p.update B (projIcc 1 p.R p.R_gt.le r) := by
  rcases le_total r 1 with h|h
  · rw [projIcc_of_le_left _ h]
    exact update_before p B h
  rcases le_total p.R r with h'|h'
  · rw [projIcc_of_right_le _ h']
    exact update_after p hB h'
  rw [projIcc_of_mem _ (show r ∈ Icc 1 p.R from ⟨h,h'⟩)]

theorem update_congr (he : EqOn B C (Icc 1 p.R)) (hr : r ∈ Icc 1 p.R) :
    p.update B r = p.update C r := by
  have hh {x : ℝ} (hx : x ∈ Icc 1 p.R) : p.H B x = p.H C x := by
    unfold H
    congr 1
    refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le hx.1]
    intro y hy
    dsimp only
    rw [he (Icc_subset_Icc_right hx.2 hy)]
  unfold update
  congr 2
  refine intervalIntegral.integral_congr ?_
  rw [uIcc_of_le hr.1]
  intro x hx
  dsimp only
  rw [hh (Icc_subset_Icc_right hr.2 hx)]

end HawkingRadiation.FiniteLayer.Data.Fixed
