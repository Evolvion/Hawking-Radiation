import HawkingRadiation.FreedomPlanck

/-! # Temperature comparison after thermal averaging -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {g f : ℝ → ℝ} {a s t k C : ℝ}

variable {u R b L : ℝ} {e : Exterior}

def tailMoment := ∫ k in Ioi 0, k^6*weight k

theorem sixth : IntegrableOn (fun k => k^6*weight k) (Ioi 0) := by
  refine ((Spectrum.integrable_moment 6).const_mul (15/π^4)).congr ?_
  filter_upwards with k
  unfold weight
  ring

theorem change_int {D : ℝ → ℝ} (hd : FinitePower D) (hc : 0 < C) :
    IntegrableOn (change D C) (Ioi 0) := by
  have he := integrableOn_Ioi_comp_mul_left_iff (fun k => D k*weight k) 0 hc
  rw [mul_zero] at he
  exact (he.mpr hd).const_mul C

theorem change_value (D : ℝ → ℝ) (hc : 0 < C) :
    (∫ k in Ioi 0, change D C k) = luminosity D := by
  have he := integral_comp_mul_left_Ioi' (fun k => D k*weight k) 0 hc
  rw [mul_zero] at he
  rw [luminosity_integral]
  simpa only [smul_eq_mul,change,integral_const_mul] using he

theorem Match.sphere_le (h : Match e u R b) (hL : 0 ≤ L)
    (he : |dilation e u R-1| ≤ L*u^2) (hs : L*u*√u ≤ 1/2) (ht : u ≤ 2*e.τ) :
    sphericalPower e ≤ liftFactor b (dilation e u R) L u * sphericalPower (reference u)
      + (16*π^2*u^2)*tailMoment := by
  have hc := change_int (exteriorSpectrum_integrable (reference u)) h.dilation_pos
  have h₁ := hc.const_mul (liftFactor b (dilation e u R) L u)
  have h₂ := sixth.const_mul (16*π^2*u^2)
  have hi := setIntegral_mono_on (exteriorSpectrum_integrable e) (h₁.add h₂)
    measurableSet_Ioi (fun _ hk => h.weight_upper hk hL he hs ht)
  simp only [Pi.add_apply] at hi
  rw [integral_add h₁ h₂,integral_const_mul,integral_const_mul,change_value _ h.dilation_pos,
    ← luminosity_integral] at hi
  exact hi

end HawkingRadiation.Freedom
