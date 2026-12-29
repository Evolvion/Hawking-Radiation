import HawkingRadiation.TransitionGeometry
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! # Exact optical-speed change in a fixed annulus

Write X = r A f and Z = A r² Q.  For a target radius r, a primitive
in s is X(s) + (r-s)A(s) + (1/r-1/s)Z(s). This eliminates both radial
integrations and makes the horizon term explicit at fixed temperature.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response
namespace Localized

variable {a b s r : ℝ} {e : Exterior}

theorem lapse_integral (he : Localized e a b) (hr : 1 ≤ r) :
    1-e.A r = ∫ s in Icc (max a r) b, radial e s := by
  have hc := (e.cA r hr).mono (Ici_subset_Ici.mpr hr)
  have hd : ∀ s ∈ Ioi r, HasDerivAt e.A (radial e s) s :=
    fun _ hs => e.dA (hr.trans_lt hs)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hd
    (fun _ hs => radial_nonneg e (hr.trans_lt hs)) e.normalized
  rw [← integral_Ioi_of_hasDerivAt_of_tendsto hc hd hi e.normalized,
    ← integral_Ici_eq_integral_Ioi]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici
    (fun s hs => (le_max_right a r).trans hs.1) ?_
  rintro s ⟨hs,hb⟩
  exact (he.support s (hr.trans hs) (fun h => hb ⟨max_le h.1 hs,h.2⟩)).1

theorem lapse_identity (he : Localized e a b) (hr : 1 < r) :
    1-e.A r = ∫ s in Icc (max a r) b, radial e s :=
  he.lapse_integral hr.le

theorem horizon_lapse (he : Localized e a b) :
    1-e.A 1 = ∫ s in Icc a b, radial e s := by
  simpa only [max_eq_left he.start.le] using he.lapse_integral le_rfl

private def X (e : Exterior) (s : ℝ) := s*e.g s
private def Z (e : Exterior) (s : ℝ) := e.A s*e.W s

private theorem dX (e : Exterior) (hs : 1 < s) :
    HasDerivAt (X e) (e.A s-Z e s/s^2-s*e.f s*radial e s) s := by
  have hp := zero_lt_one.trans hs
  have hf := e.f_pos hs
  refine ((hasDerivAt_id' s).fun_mul (e.dg hs)).congr_deriv ?_
  unfold Exterior.g Z Exterior.W Exterior.Q radial Exterior.U
  field_simp
  ring

private theorem dZ (e : Exterior) (hs : 1 < s) :
    HasDerivAt (Z e) ((s^2-5*s^2*e.f s)*radial e s + 2*s^2*tangential e s) s := by
  have hp := zero_lt_one.trans hs
  have ha : HasDerivAt e.A (radial e s) s := e.dA hs
  refine (ha.fun_mul (e.dW hs)).congr_deriv ?_
  unfold Exterior.W radial tangential
  field_simp
  ring

private def primitive (e : Exterior) (r s : ℝ) :=
  X e s + (r-s)*e.A s + (1/r-1/s)*Z e s

private def rate (e : Exterior) (r s : ℝ) :=
  (r-s-s*e.f s)*radial e s +
    (1/r-1/s)*((s^2-5*s^2*e.f s)*radial e s + 2*s^2*tangential e s)

private theorem dprimitive (e : Exterior) (r : ℝ) (hs : 1 < s) :
    HasDerivAt (primitive e r) (rate e r s) s := by
  have hp := zero_lt_one.trans hs
  have h₁ : HasDerivAt e.A (radial e s) s := e.dA hs
  have h₂ := (hasDerivAt_const s (1:ℝ)).fun_div (hasDerivAt_id' s) hp.ne'
  refine (((dX e hs).fun_add (((hasDerivAt_id' s).const_sub r).fun_mul h₁)).fun_add
    ((h₂.const_sub (1/r)).fun_mul (dZ e hs))).congr_deriv ?_
  unfold rate
  ring

private theorem rate_continuous (he : Localized e a b) (r : ℝ) :
    ContinuousOn (rate e r) (Ici 1) := by
  have hc := he.cr
  have hd := he.ct
  have hf := e.cf
  have hp (s : ℝ) (hs : s ∈ Ici (1:ℝ)) : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  unfold rate
  fun_prop (disch := exact hp)

private theorem primitive_continuous (e : Exterior) (r : ℝ) :
    ContinuousOn (primitive e r) (Ici 1) := by
  have hc := e.cA
  have hd := e.cP
  have hf := e.cf
  have hp (s : ℝ) (hs : s ∈ Ici (1:ℝ)) : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  unfold primitive X Z Exterior.g Exterior.W Exterior.Q
  fun_prop (disch := exact hp)

private theorem primitive_integral (he : Localized e a b) (hr : 1 < r) :
    (∫ s in Icc (1:ℝ) r, rate e r s) = primitive e r r - primitive e r 1 := by
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hr.le]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.le
    ((primitive_continuous e r).mono Icc_subset_Ici_self)
    (fun s hs => dprimitive e r hs.1)
    (((he.rate_continuous r).mono Icc_subset_Ici_self).intervalIntegrable_of_Icc hr.le)

private theorem weighted_rate (he : Localized e a b) (hr : 1 < r) :
    (∫ s in Icc a b, (Icc (1:ℝ) r).indicator (rate e r) s) =
      primitive e r r - primitive e r 1 := by
  rw [setIntegral_indicator measurableSet_Icc,← he.primitive_integral hr]
  symm
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc inter_subset_right ?_
  rintro s ⟨hs,hb⟩
  obtain ⟨h₁,h₂⟩ := he.support s hs.1 (fun h => hb ⟨h,hs⟩)
  simp [rate,h₁,h₂]

private theorem speed_rate (e : Exterior) (hr : 1 < r) (hs : 1 ≤ s) :
    hu r s (e.f s) * radial e s + hv r s * tangential e s =
      -(1-1/r)^2 * radial e s + 1/r * (Icc (1:ℝ) r).indicator (rate e r) s := by
  have hp := zero_lt_one.trans hr
  have hq := zero_lt_one.trans_le hs
  rcases lt_or_ge r s with hh|hh
  · rw [hu,ite_eq_left hh,hv,max_eq_right (sub_nonpos.mpr hh.le),
      indicator_of_notMem (show s ∉ Icc (1:ℝ) r from fun h => hh.not_ge h.2)]
    ring
  · rw [hu,ite_eq_right hh.not_gt,hv,max_eq_left (sub_nonneg.mpr hh),
      indicator_of_mem (show s ∈ Icc (1:ℝ) r from ⟨hs,hh⟩)]
    unfold rate
    field_simp
    ring

theorem speed_identity (he : Localized e a b) (hr : 1 < r) :
    e.g r - Layer.RN e.τ r = speedChange e e.f a b r := by
  have hp := zero_lt_one.trans hr
  have hs : Icc a b ⊆ Ici (1:ℝ) := fun _ h => he.start.le.trans h.1
  have h₁ := (he.cr.mono hs).integrableOn_Icc (μ := volume)
  have h₂ := ((he.rate_continuous r).mono hs).integrableOn_Icc (μ := volume)
  unfold speedChange
  rw [setIntegral_congr_fun measurableSet_Icc
    (show EqOn (fun s => hu r s (e.f s) * radial e s + hv r s * tangential e s)
      (fun s => -(1-1/r)^2 * radial e s + 1/r * (Icc (1:ℝ) r).indicator (rate e r) s)
      (Icc a b) from fun s h => speed_rate e hr (hs h)),
    integral_add (h₁.const_mul _) ((h₂.indicator measurableSet_Icc).const_mul _),
    integral_const_mul,integral_const_mul,← he.horizon_lapse,he.weighted_rate hr]
  unfold primitive X Z Layer.RN Exterior.τ Exterior.W Exterior.Q
  rw [show e.g 1 = 0 by simp [Exterior.g,e.horizon]]
  field_simp
  ring

end Localized
end HawkingRadiation.Response
