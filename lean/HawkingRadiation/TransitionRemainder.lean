import HawkingRadiation.TransitionLinear

/-! # Dominated convergence of the normalized remainder -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

def change (e : Exterior) (τ r : ℝ) :=
  (1/e.g r - 1/(Charged.exterior τ).g r)*pairing (Charged.exterior τ) e r

def remainder (e : Exterior) (τ a b r : ℝ) :=
  (change e τ r - linear e τ a b r) / size e a b

def controlled (e : Exterior) (τ a b C : ℝ) : Prop :=
  ∀ r : ℝ, 1 < r →
    |1/e.g r - 1/(Charged.exterior τ).g r| ≤ C * size e a b / r ∧
    |1/e.g r - 1/(Charged.exterior τ).g r - density e τ a b r| ≤ C * (size e a b)^2 / r

theorem uniform_control (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∃ η : ℝ, 0 < η ∧ ∀ e : Exterior,
      Localized e a b → e.τ = τ → size e a b ≤ η → controlled e τ a b C := by
  obtain ⟨C,hC,η,hη,h⟩ := inverse_estimate ha hab hτ
  refine ⟨C,hC,η,hη,?_⟩
  intro e he ht hm r hr
  have hh : (Charged.exterior τ).g r = Layer.RN τ r := by
    rw [Charged.exterior_eq hτ,Exterior.g]
    exact one_mul _
  rw [hh,density,neg_div,sub_neg_eq_add]
  exact h e he ht hm r hr

theorem change_continuous (e : Exterior) (τ : ℝ) : ContinuousOn (change e τ) (Ioi 1) := by
  intro x hx
  have h (f : Exterior) : ContinuousAt (fun y => 1/f.g y) x :=
    continuousAt_const.div (f.dg hx).continuousAt (f.speed_bounds hx).1.ne'
  exact ((h e).sub (h (Charged.exterior τ))).continuousWithinAt.mul
    (pairing_continuous _ _ x hx)

variable {C : ℝ}

theorem change_integrable (hc : 0 < C) (hm : 0 < size e a b)
    (hd : controlled e τ a b C) : IntegrableOn (change e τ) (Ioi 1) := by
  refine Integrable.mono' ((decay_integrable zero_lt_one).const_mul
      (C*size e a b*envelope (Charged.exterior τ)))
    ((change_continuous e τ).aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  rw [Real.norm_eq_abs]
  exact pairing_majorant _ _ hx (mul_pos hc hm).le (hd x hx).1

theorem remainder_integrable (hc : 0 < C) (hm : 0 < size e a b)
    (hd : controlled e τ a b C) (he : Localized e a b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (remainder e τ a b) (Ioi 1) :=
  ((change_integrable hc hm hd).sub (linear_integrable he hτ)).div_const _

theorem remainder_eq (hc : 0 < C) (hm : 0 < size e a b)
    (hd : controlled e τ a b C) (he : Localized e a b) (ht : e.τ = τ) :
    (∫ r in Ioi 1, remainder e τ a b r) =
      (sphericalPower e - Charged.power τ - firstVariation e a b (lapsePrice τ) (stressPrice τ)) /
        size e a b := by
  have hτ : τ ∈ Ioc (0:ℝ) 1 := ht ▸ e.temperature
  have hp := power_difference (ht.trans (Charged.temperature hτ).symm)
    (mul_pos hc hm).le (fun x hx => (hd x hx).1)
  unfold remainder
  rw [integral_div,integral_sub (change_integrable hc hm hd) (linear_integrable he hτ),
    linear_eq he hτ]
  exact congrArg (fun x => (x - ∫ r in Ioi 1, linear e τ a b r)/size e a b) hp.symm

private theorem split_estimate {x y u v m : ℝ} (hm : 0 < m)
    (hx : |x| ≤ C*m/r) (hy : |x-y| ≤ C*m^2/r) :
    |(x*u-y*v)/m| ≤ C/r*|u-v| + C*m/r*|v| := by
  have h₁ : |x/m| ≤ C/r := by
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
    exact hx.trans_eq (by ring)
  have h₂ : |(x-y)/m| ≤ C*m/r := by
    rw [abs_div,abs_of_pos hm,div_le_iff₀ hm]
    exact hy.trans_eq (by ring)
  rw [show (x*u-y*v)/m = x/m*(u-v) + (x-y)/m*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _))
    (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))

theorem remainder_bound (hm : 0 < size e a b)
    (hd : controlled e τ a b C) (hr : 1 < r) :
    |remainder e τ a b r| ≤ C/r*|pairing (Charged.exterior τ) e r -
        pairing (Charged.exterior τ) (Charged.exterior τ) r| +
        C*size e a b/r*|pairing (Charged.exterior τ) (Charged.exterior τ) r| :=
  split_estimate hm (hd r hr).1 (hd r hr).2

theorem remainder_majorant (hc : 0 < C) (hm : 0 < size e a b)
    (hsmall : size e a b ≤ 1) (hd : controlled e τ a b C) (hr : 1 < r) :
    ‖remainder e τ a b r‖ ≤ 3*C*envelope (Charged.exterior τ)*decay r := by
  let A := Charged.exterior τ
  have hr' := zero_lt_one.trans hr
  have h₁ := (abs_sub _ _).trans (add_le_add (pairing_bound A e hr) (pairing_bound A A hr))
  have h₂ : C*size e a b/r ≤ C/r :=
    div_le_div_of_nonneg_right (mul_le_of_le_one_right hc.le hsmall) hr'.le
  rw [Real.norm_eq_abs]
  refine (remainder_bound hm hd hr).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ C/r))
    (mul_le_mul h₂ (pairing_bound A A hr) (abs_nonneg _) (by positivity))).trans_eq ?_
  unfold A decay
  ring

end HawkingRadiation.Response
