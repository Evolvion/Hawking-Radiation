import HawkingRadiation.MatchedWave

/-! # The shifted incoming wave on the finite matching interval

Differentiating the static harmonic shift cancels both terms linear
in frequency. The calculation applies separately to the two real
components of the incoming solution.
-/

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched
open ReferenceWave Transfer

variable {e : Exterior} {α β b t δ μ k r : ℝ}

namespace Profile
variable (h : Profile e α β b δ μ)
include h

theorem travel_floor (hr : 2 ≤ r) : β ≤ e.g r := by
  rcases le_total r b with hrb | hbr
  · have hg := (e.speed_bounds (show 1 < r by linarith)).1
    exact (h.middle r ⟨hr,hrb⟩).trans
      (mul_le_of_le_one_left hg.le (e.lapse_le_one (by linarith)))
  have hb := h.middle b ⟨by linarith [h.radius],le_rfl⟩
  rw [Exterior.g,(h.tail b le_rfl).2,(h.tail b le_rfl).1,one_mul,one_mul] at hb
  rw [Exterior.g,(h.tail r hbr).2,(h.tail r hbr).1,one_mul]
  exact hb.trans (sub_le_sub_left (div_le_div_of_nonneg_left h.mass_pos.le h.radius_pos hbr) 1)

theorem travel_controlled (hr : 2 ≤ r) :
    IntegrableOn (travel e.g) (Ioi r) ∧ lead e.g r ∈ Icc 0 (1/(β*r)) :=
  travel_control (by linarith) h.lower
    (fun _ hx => (e.dg ((by linarith : 1 < r).trans hx)).continuousAt.continuousWithinAt)
    (fun _ hx => h.travel_floor (hr.trans hx.le))

theorem dlead (hr : 2 < r) : HasDerivAt (lead e.g) (-travel e.g r) r := by
  have hc : ContinuousOn (travel e.g) (Ioi 2) := by
    intro x hx
    have hx' : 1 < x := by linarith [show 2 < x from hx]
    have hg := (e.speed_bounds hx').1
    have hp := zero_lt_one.trans hx'
    exact continuousWithinAt_const.div
      ((e.dg hx').continuousAt.continuousWithinAt.mul (continuousWithinAt_id.pow 2))
      (by dsimp; positivity)
  have hi := (h.travel_controlled (r := 2) le_rfl).1
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
    (hi.mono_set Ioc_subset_Ioi_self)
  have hd := intervalIntegral.integral_hasDerivAt_right hi'
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (isOpen_Ioi.mem_nhds hr))
  apply (hd.const_sub (lead e.g 2)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with x hx
  rw [← intervalIntegral.integral_Ioi_sub_Ioi hi hx.le]
  unfold lead
  rw [sub_sub_cancel]

end Profile

namespace Transport

def shifted (q : Wave (thermal e t) k (Ioi t)) (r : ℝ) :=
  q.u (t*r) + r^2*k*t*lead e.g r*q.v (t*r)

def slope (q : Wave (thermal e t) k (Ioi t)) (r : ℝ) :=
  -(k^2*t^2*r^2*lead e.g r/e.g r)*q.u (t*r)

variable (q : Wave (thermal e t) k (Ioi t)) (h : Profile e α β b δ μ)
    (hs : e.τ = 4*π*t)
include h hs

theorem dshifted (hr : 2 < r) : HasDerivAt (shifted q) (slope q r) r := by
  have ht := h.time hs
  have hr' : 1 < r := by linarith
  have hp := zero_lt_one.trans hr'
  have hg := (e.speed_bounds hr').1
  have hx := lt_mul_of_one_lt_right ht hr'
  have hu := (q.du hx).comp r ((hasDerivAt_id' r).const_mul t)
  have hv := (q.dv hx (ht.trans hx)).comp r ((hasDerivAt_id' r).const_mul t)
  have hm := ((((hasDerivAt_id' r).fun_pow 2).mul_const k).mul_const t).fun_mul (h.dlead hr)
  refine (hu.fun_add (hm.fun_mul hv)).congr_deriv ?_
  simp only [slope,travel,thermal,mul_div_cancel_left₀ _ ht.ne',Function.comp_apply,
    Nat.cast_ofNat,Nat.reduceSub,pow_one,mul_one]
  field_simp
  ring

end Transport
end HawkingRadiation.Matched
