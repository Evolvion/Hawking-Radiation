import HawkingRadiation.Optical
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Inverting the optical flight

The radial flight coordinate is a decreasing bijection from (1,∞) to ℝ.
The bound g(r) ≤ r−1 controls both ends by the logarithmic coordinate.
Its single inverse works at every duration and has the required velocity.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Exterior

variable (e : Exterior) {t d r ρ : ℝ}

/-- Signed optical depth below the reference radius d. -/
def flight (t d r : ℝ) : ℝ := ∫ u in r..d, t / e.g u

@[simp] theorem flight_self (t d : ℝ) : e.flight t d d = 0 := by simp [flight]

theorem dflight (hd : 1 < d) (hr : 1 < r) :
    HasDerivAt (e.flight t d) (-(t/e.g r)) r := by
  have hc : ContinuousOn (fun u => t / e.g u) (Ioi 1) := by
    have hg : ContinuousOn e.g (Ici 1) := e.cA.mul e.cf
    exact continuousOn_const.div (hg.mono Ioi_subset_Ici_self)
      (fun u hu => (e.speed_bounds hu).1.ne')
  exact intervalIntegral.integral_hasDerivAt_left
    (hc.mono (ordConnected_Ioi.uIcc_subset hr hd)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr)
    (isOpen_Ioi.continuousOn_iff.mp hc hr)

theorem flight_continuous (t : ℝ) (hd : 1 < d) : ContinuousOn (e.flight t d) (Ioi 1) :=
  fun _ hr => (e.dflight hd hr).continuousAt.continuousWithinAt

theorem flight_strictAnti (ht : 0 < t) (hd : 1 < d) :
    StrictAntiOn (e.flight t d) (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (e.flight_continuous t hd)
  intro x hx
  have hx' : 1 < x := interior_subset hx
  rw [(e.dflight hd hx').deriv]
  exact neg_neg_of_pos (div_pos ht (e.speed_bounds hx').1)

theorem flight_nonneg (ht : 0 < t) (hr : 1 < r) (hd : r ≤ d) :
    0 ≤ e.flight t d r := by
  simpa only [flight_self] using (e.flight_strictAnti ht (hr.trans_le hd)).antitoneOn
    (mem_Ioi.mpr hr) (mem_Ioi.mpr (hr.trans_le hd)) hd

theorem flight_log_anti (ht : 0 < t) (hd : 1 < d) :
    AntitoneOn (fun r => e.flight t d r + t * log (r-1)) (Ioi 1) := by
  have hD (r : ℝ) (hr : 1 < r) :=
    (e.dflight (t := t) hd hr).fun_add
      ((((hasDerivAt_id' r).sub_const 1).log (sub_pos.mpr hr).ne').const_mul t)
  apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
  · exact fun _ hr => (hD _ hr).continuousAt.continuousWithinAt
  · exact fun _ hr => (hD _ (interior_subset hr)).differentiableAt.differentiableWithinAt
  intro r hr
  have hr' : 1 < r := interior_subset hr
  rw [(hD _ hr').deriv]
  have h := e.speed_bounds hr'
  have hg : e.g r ≤ r-1 := by
    have hm : 2-r ≤ 1/r := by
      rw [le_div_iff₀ (zero_lt_one.trans hr')]
      linarith [sq_nonneg (r-1)]
    linarith only [hm,h.2.1,h.2.2]
  rw [← mul_div_assoc, mul_one]
  linarith only [div_le_div_of_nonneg_left ht.le h.1 hg]

/-- At every prescribed depth, an explicit logarithmic comparison radius
and d bracket the true radius. -/
theorem flight_surj (ht : 0 < t) (hd : 1 < d) (s : ℝ) :
    ∃ r, 1 < r ∧ e.flight t d r = s := by
  let x := 1 + exp (log (d-1) - s/t)
  have hx : 1 < x := lt_add_of_pos_right _ (exp_pos _)
  have he : t * log (x-1) = t * log (d-1) - s := by
    unfold x
    rw [add_sub_cancel_left, log_exp]
    field_simp
  have hsub : uIcc x d ⊆ Ioi 1 := ordConnected_Ioi.uIcc_subset hx hd
  have hmem : s ∈ uIcc (e.flight t d x) (e.flight t d d) := by
    have hm := e.flight_log_anti ht hd
    rw [mem_uIcc]
    rcases le_total x d with h|h
    · have h₁ := hm hx hd h
      have h₂ := mul_le_mul_of_nonneg_left
        (log_le_log (sub_pos.mpr hx) (sub_le_sub_right h 1)) ht.le
      right
      constructor <;> linarith only [he,h₁,h₂,e.flight_self t d]
    · have h₁ := hm hd hx h
      have h₂ := mul_le_mul_of_nonneg_left
        (log_le_log (sub_pos.mpr hd) (sub_le_sub_right h 1)) ht.le
      left
      constructor <;> linarith only [he,h₁,h₂,e.flight_self t d]
  obtain ⟨r,hr,hf⟩ := intermediate_value_uIcc ((e.flight_continuous t hd).mono hsub) hmem
  exact ⟨r,hsub hr,hf⟩

theorem flight_tendsto (ht : 0 < t) (hd : 1 < d) :
    Tendsto (e.flight t d) (𝓝[>] 1) atTop := by
  apply tendsto_atTop.2
  intro s
  obtain ⟨r,hr,he⟩ := e.flight_surj ht hd s
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hr)] with x hx hx'
  rw [← he]
  exact ((e.flight_strictAnti ht hd) hx hr hx').le

/-- A common trajectory on the whole optical half-line, with its exact
hitting times. The chosen inverse is differentiable even at zero. -/
theorem exists_inward_inverse (ht : 0 < t) (hd : 1 < d) :
    ∃ R : ℝ → ℝ, (∀ s ≥ 0, e.Inward t d s R) ∧
      (∀ r, 1 < r → R (e.flight t d r) = r) ∧
      (∀ s, e.flight t d (R s) = s) ∧
      (∀ s, HasDerivAt R (-e.g (R s) / t) s) := by
  choose R hR he using e.flight_surj ht hd
  have hm := e.flight_strictAnti ht hd
  have hleft (r : ℝ) (hr : 1 < r) : R (e.flight t d r) = r :=
    hm.injOn (hR _) hr (he _)
  have hc : Continuous R := by
    refine continuous_iff_continuousAt.mpr fun s => tendsto_order.mpr ⟨?_,?_⟩
    · intro a ha
      rcases le_or_gt a 1 with h|h
      · exact Eventually.of_forall fun x => h.trans_lt (hR x)
      have hu := hm h (hR s) ha
      rw [he] at hu
      filter_upwards [eventually_lt_nhds hu] with x hx
      exact (hm.lt_iff_gt (hR x) h).mp (by rwa [he])
    · intro a ha
      have h := (hR s).trans ha
      have hu := hm (hR s) h ha
      rw [he] at hu
      filter_upwards [eventually_gt_nhds hu] with x hx
      exact (hm.lt_iff_gt h (hR x)).mp (by rwa [he])
  have hder (s : ℝ) : HasDerivAt R (-e.g (R s) / t) s := by
    have hg := (e.speed_bounds (hR s)).1
    apply (HasDerivAt.of_local_left_inverse (hc.continuousAt (x := s))
      (e.dflight (t := t) hd (hR s)) (neg_ne_zero.mpr (div_ne_zero ht.ne' hg.ne')) (Eventually.of_forall he)).congr_deriv
    rw [inv_neg, inv_div, neg_div]
  refine ⟨R,?_,hleft,he,hder⟩
  intro s _
  refine ⟨ht,by simpa using hleft d hd,hc.continuousOn,?_,fun u _ => hder u⟩
  intro u hu
  refine ⟨hR u,(hm.le_iff_ge hd (hR u)).mp ?_⟩
  rw [e.flight_self, he]
  exact hu.1

theorem exists_inward (ht : 0 < t) (hd : 1 < d) :
    ∃ R : ℝ → ℝ, ∀ s ≥ 0, e.Inward t d s R := by
  obtain ⟨R,hR,_⟩ := e.exists_inward_inverse ht hd
  exact ⟨R,hR⟩

theorem inward_to (ht : 0 < t) (hd : 1 < d) (hρ : d ≤ ρ) :
    0 ≤ e.flight t ρ d ∧ ∃ Y : ℝ → ℝ, e.Inward t ρ (e.flight t ρ d) Y ∧
      Y (e.flight t ρ d) = d := by
  obtain ⟨Y,hY,he,_⟩ := e.exists_inward_inverse ht (hd.trans_le hρ)
  have hz := e.flight_nonneg ht hd hρ
  exact ⟨hz,Y,hY _ hz,he d hd⟩

end HawkingRadiation.Exterior
