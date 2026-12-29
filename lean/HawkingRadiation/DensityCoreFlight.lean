import HawkingRadiation.DensityOptical
import HawkingRadiation.Flight

/-! # Constructing the mixed-coordinate radius

The harmonic integral is extended outside d by freezing the factor r².
This gives a global inverse on the real line. At optical time one we
join the ordinary flight through the same radius.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e : Exterior} {t u x : ℝ}

private def inverseSpeed (e : Exterior) (t x : ℝ) :=
  t / (min x (101/100) ^ 2 * e.g x)

private def depth (e : Exterior) (t x : ℝ) :=
  ∫ w in x..(101/100), inverseSpeed e t w

private theorem top_gt : (1:ℝ) < 101/100 := by norm_num

private theorem inverseSpeed_pos (e : Exterior) (ht : 0 < t) (hx : 1 < x) :
    0 < inverseSpeed e t x := by
  have hh := (e.speed_bounds hx).1
  have hw := zero_lt_one.trans hx
  unfold inverseSpeed; positivity

private theorem depth_deriv (e : Exterior) (t : ℝ) (hx : 1 < x) :
    HasDerivAt (depth e t) (-(inverseSpeed e t x)) x := by
  have hc : ContinuousOn (inverseSpeed e t) (Ioi 1) := by
    have hg : ContinuousOn e.g (Ici 1) := e.cA.mul e.cf
    apply continuousOn_const.div (((continuousOn_id.inf continuousOn_const).pow 2).mul
      (hg.mono Ioi_subset_Ici_self))
    intro z hz
    have hh := (e.speed_bounds hz).1
    have hw := zero_lt_one.trans (show 1 < z from hz)
    change min z (101/100) ^ 2 * e.g z ≠ 0
    positivity
  exact intervalIntegral.integral_hasDerivAt_left
    (hc.mono (ordConnected_Ioi.uIcc_subset hx top_gt)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx)
    (isOpen_Ioi.continuousOn_iff.mp hc hx)

private theorem depth_cont (e : Exterior) (t : ℝ) :
    ContinuousOn (depth e t) (Ioi 1) :=
  fun _ hx => (depth_deriv e t hx).continuousAt.continuousWithinAt

private theorem depth_anti (e : Exterior) (ht : 0 < t) :
    StrictAntiOn (depth e t) (Ioi 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioi _) (depth_cont e t)
  intro x hx
  have hx' : 1 < x := interior_subset hx
  rw [(depth_deriv e t hx').deriv]
  exact neg_neg_of_pos (inverseSpeed_pos e ht hx')

private theorem depth_surj (e : Exterior) (ht : 0 < t) (s : ℝ) :
    ∃ r, 1 < r ∧ depth e t r = s := by
  let T := t/(101/100)^2
  have hT : 0 < T := by unfold T; positivity
  obtain ⟨x,hx,he⟩ := e.flight_surj hT top_gt s
  have hd : AntitoneOn (fun z => depth e t z - e.flight T (101/100) z) (Ioi 1) := by
    have hh (z : ℝ) (hz : 1 < z) :=
      (depth_deriv e t hz).fun_sub (e.dflight (t := T) top_gt hz)
    apply antitoneOn_of_deriv_nonpos (convex_Ioi _)
    · exact fun _ hz => (hh _ hz).continuousAt.continuousWithinAt
    · exact fun _ hz => (hh _ (interior_subset hz)).differentiableAt.differentiableWithinAt
    intro z hz
    have hz' : 1 < z := interior_subset hz
    have hg := (e.speed_bounds hz').1
    have hp := zero_lt_one.trans hz'
    rw [(hh z hz').deriv,sub_nonpos,neg_le_neg_iff]
    unfold T inverseSpeed
    rw [div_div]
    exact div_le_div_of_nonneg_left ht.le (by positivity)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (min_le_right _ _) 2) hg.le)
  have hz : depth e t (101/100) = 0 := by simp [depth]
  have hw : s ∈ uIcc (depth e t x) (depth e t (101/100)) := by
    rw [mem_uIcc]
    rcases le_total x (101/100) with h|h
    · have h₁ := hd hx top_gt h
      have h₂ := e.flight_nonneg hT hx h
      right
      constructor <;> linarith only [he,h₁,h₂,hz,e.flight_self T (101/100)]
    have h₁ := hd top_gt hx h
    have h₂ := (e.flight_strictAnti hT top_gt).antitoneOn top_gt hx h
    left
    constructor <;> linarith only [he,h₁,h₂,hz,e.flight_self T (101/100)]
  have hs : uIcc x (101/100) ⊆ Ioi (1:ℝ) := ordConnected_Ioi.uIcc_subset hx top_gt
  obtain ⟨r,hr,hf⟩ := intermediate_value_uIcc ((depth_cont e t).mono hs) hw
  exact ⟨_,hs hr,hf⟩

private theorem inverse (e : Exterior) (ht : 0 < t) :
    ∃ R : ℝ → ℝ, Continuous R ∧ R 0 = 101/100 ∧
      (∀ s ≥ 0, R s ∈ Ioc 1 (101/100)) ∧
      (∀ s ≥ 0, HasDerivAt R (- ((R s)^2*e.g (R s))/t) s) := by
  choose R hR he using depth_surj e ht
  have hm := depth_anti e ht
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
  have hz : depth e t (101/100) = 0 := by simp [depth]
  have hr (s : ℝ) (hs : 0 ≤ s) : R s ∈ Ioc 1 (101/100) :=
    ⟨hR s,(hm.le_iff_ge top_gt (hR s)).mp (by rwa [hz,he])⟩
  refine ⟨R,hc,hm.injOn (hR _) top_gt ((he _).trans hz.symm),hr,?_⟩
  intro s hs
  have hp := inverseSpeed_pos e ht (hR s)
  apply (HasDerivAt.of_local_left_inverse (hc.continuousAt (x := s))
    (depth_deriv e t (hR s)) (neg_ne_zero.mpr hp.ne') (Eventually.of_forall he)).congr_deriv
  rw [inv_neg,inverseSpeed,min_eq_left (hr _ hs).2,inv_div,neg_div]

/-- At every prescribed start in (0,1] the exact mixed coordinate
exists, with the same radius function on the two sides of the switch. -/
theorem exists_core (he : e.τ = 4*π*t) (hu : u ∈ Ioc (0:ℝ) 1) :
    ∃ r : ℝ → ℝ, Core e t u r := by
  have ht := pos_of_mul_pos_right (he ▸ e.temperature.1 : 0 < 4*π*t) (by positivity)
  obtain ⟨X,hX,hX₀,hXr,hXd⟩ := inverse e ht
  have hx := hXr (1-u) (sub_nonneg.mpr hu.2)
  obtain ⟨Y,hY,_,_,hYd⟩ := e.exists_inward_inverse ht hx.1
  let r (s : ℝ) := if s ≤ 1 then X (s-u) else Y (s-1)
  have hc : Continuous Y := continuous_iff_continuousAt.mpr fun z => (hYd z).continuousAt
  have hy : Y 0 = X (1-u) := (hY 0 le_rfl).start
  have hcr : Continuous r := by
    refine Continuous.if_le (hX.comp (continuous_id.sub continuous_const))
      (hc.comp (continuous_id.sub continuous_const)) continuous_id continuous_const ?_
    intro z hz
    change z = 1 at hz
    simp [hz,hy]
  refine ⟨r,he,hu,?_,?_,hcr.continuousOn,?_⟩
  · simp [r,hu.2,hX₀]
  · intro s hs
    unfold r
    split
    · exact hXr _ (sub_nonneg.mpr hs)
    next hw =>
      have hz := sub_nonneg.mpr (not_le.mp hw).le
      have hh := (hY _ hz).region _ (right_mem_Icc.mpr hz)
      exact ⟨hh.1,hh.2.trans hx.2⟩
  intro s hs hs'
  rcases lt_or_gt_of_ne hs' with hx|hx'
  · have hh := sub_nonneg.mpr hs.le
    have hu' := hXr _ hh
    have ha := e.A_pos hu'.1.le
    have hd := (hXd _ hh).comp s ((hasDerivAt_id' s).sub_const u)
    apply (hd.congr_of_eventuallyEq (f₁ := r) ?_).congr_deriv
    · unfold speed jac Exterior.Dcore Exterior.potential
      simp only [r,ite_eq_left hx.le]
      field_simp
    filter_upwards [Iio_mem_nhds hx] with z hz
    exact ite_eq_left (show z ≤ 1 by exact le_of_lt hz)
  have hh := sub_nonneg.mpr hx'.le
  have hu' := (hY _ hh).region _ (right_mem_Icc.mpr hh)
  have ha := e.A_pos hu'.1.le
  have hz := zero_lt_one.trans hu'.1
  have hd := (hYd (s-1)).comp s ((hasDerivAt_id' s).sub_const 1)
  apply (hd.congr_of_eventuallyEq (f₁ := r) ?_).congr_deriv
  · unfold speed jac Exterior.Dcore Exterior.potential
    simp only [r,ite_eq_right hx'.not_ge]
    field_simp
  filter_upwards [Ioi_mem_nhds hx'] with z hz
  exact ite_eq_right (not_le.mpr (show 1 < z from hz))

/-- The extension outside the admissible optical interval is immaterial. -/
def mixedRadius (e : Exterior) (t u : ℝ) : ℝ → ℝ := by
  classical
  exact if h : ∃ r, Core e t u r then h.choose else fun _ => 1

theorem mixedRadius_core (he : e.τ = 4*π*t) (hu : u ∈ Ioc (0:ℝ) 1) :
    Core e t u (mixedRadius e t u) := by
  have hh := exists_core he hu
  rw [mixedRadius,dite_eq_left hh]
  exact hh.choose_spec

private theorem fixed {s z : ℝ} {F : ℝ → ℝ} (hs : s ≤ z) (hc : ContinuousOn F (Icc s z))
    (hd : ∀ x ∈ Ioo s z, HasDerivAt F 1 x) : F z - z = F s - s := by
  have hh := hc.sub (continuousOn_id' _)
  have he (x : ℝ) (hx : x ∈ Ioo s z) := (hd x hx).fun_sub (hasDerivAt_id' x)
  have h₁ := anti hs hh (fun x hx _ => ⟨_,he x hx,by norm_num⟩)
  have h₂ := anti hs hh.neg (fun x hx _ => ⟨_,(he x hx).neg,by norm_num⟩)
  exact h₁.antisymm (neg_le_neg_iff.mp h₂)

variable {r R : ℝ → ℝ} {s : ℝ}

private theorem Core.harmonic_time (h : Core e t u r) (hs : u ≤ s) (hs' : s ≤ 1) :
    depth e t (r s) = s-u := by
  have hc : ContinuousOn (fun x => depth e t (r x)) (Icc u s) :=
    (depth_cont e t).comp (h.cont.mono Icc_subset_Ici_self) (fun x hx => (h.region x hx.1).1)
  have hh : depth e t (r s) - s = depth e t (r u)-u := by
    apply fixed hs hc
    intro x hx
    have hg := h.region x hx.1.le
    have ht := h.pos
    have hr := zero_lt_one.trans hg.1
    have hm := (e.speed_bounds hg.1).1
    have ha := e.A_pos hg.1.le
    apply ((depth_deriv e t hg.1).comp x (h.ode x hx.1 (hx.2.trans_le hs').ne)).congr_deriv
    rw [inverseSpeed,min_eq_left hg.2,speed,jac,ite_eq_left (hx.2.le.trans hs'),
      Exterior.Dcore,Exterior.potential]
    field_simp
  rw [h.top,show depth e t (101/100) = 0 by simp [depth]] at hh
  linarith

theorem Core.late_time (h : Core e t u r) (hs : 1 ≤ s) :
    e.flight t (r 1) (r s) = s-1 := by
  have hw := (h.region 1 h.start.2).1
  have hc : ContinuousOn (fun x => e.flight t (r 1) (r x)) (Icc 1 s) :=
    (e.flight_continuous t hw).comp (h.cont.mono (fun _ hx => h.start.2.trans hx.1))
      (fun x hx => (h.region x (h.start.2.trans hx.1)).1)
  have hh : e.flight t (r 1) (r s) - s = e.flight t (r 1) (r 1)-1 := by
    apply fixed hs hc
    intro x hx
    have hg := h.region x (h.start.2.trans hx.1.le)
    have ht := h.pos
    have hr := zero_lt_one.trans hg.1
    have hm := (e.speed_bounds hg.1).1
    have ha := e.A_pos hg.1.le
    apply ((e.dflight hw hg.1).comp x (h.ode x (h.start.2.trans_lt hx.1) hx.1.ne')).congr_deriv
    rw [speed,jac,ite_eq_right hx.1.not_ge, Exterior.Dcore,Exterior.potential]
    field_simp
  rw [e.flight_self] at hh
  linarith

theorem Core.unique (h : Core e t u r) (g : Core e t u R) :
    EqOn r R (Ici u) := by
  have hh (x : ℝ) (hx : u ≤ x) (hx' : x ≤ 1) : r x = R x :=
    (depth_anti e h.pos).injOn (h.region _ hx).1 (g.region _ hx).1
      ((h.harmonic_time hx hx').trans (g.harmonic_time hx hx').symm)
  intro x hx
  rcases le_total x 1 with hz|hz
  · exact hh _ hx hz
  have hs := g.late_time hz
  rw [← hh 1 h.start.2 le_rfl] at hs
  exact (e.flight_strictAnti h.pos (h.region _ h.start.2).1).injOn
    (h.region _ hx).1 (g.region _ hx).1 ((h.late_time hz).trans hs.symm)

end HawkingRadiation.Density
