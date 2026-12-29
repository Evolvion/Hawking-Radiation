import HawkingRadiation.InnerRow

/-! # The optical second moment from a fixed band

The flight estimate for the true incoming solution is used before
expanding any row in powers of the temperature. This keeps the moment
bound independent of the perturbative expansion it supports.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Transfer Density

variable {e : Exterior} {t u s b ρ x y : ℝ} {r : ℝ → ℝ}

def budget (u : ℝ) (h : ℝ → ℝ) := ∫ s in Ioi u, Density.weight s*h s

theorem weighted_integrable (h : Core e t u r) :
    IntegrableOn (fun s => Density.weight s * speed e t r s) (Ioi u) := by
  have hi := (h.exact_mass le_rfl).1
  apply Integrable.mono' hi (weight_cont.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := (h.speed_pos (le_of_lt hs)).le
  rw [Pi.mul_apply,norm_of_nonneg (mul_nonneg (Density.weight_nonneg _) hp)]
  exact mul_le_of_le_one_left hp (Density.weight_le _)

theorem weighted_nonneg (h : Core e t u r) :
    0 ≤ budget u (speed e t r) := setIntegral_nonneg measurableSet_Ioi fun _ hs =>
  mul_nonneg (Density.weight_nonneg _) (h.speed_pos (le_of_lt hs)).le

/-- The signed optical flight controls mixed time even across the switch. -/
theorem flight_comparison (h : Core e t u r) (hρ : 101/100 ≤ ρ) (hs : u ≤ s) :
    s ≤ u + e.flight t ρ (r s) := by
  let F (z : ℝ) := z - e.flight t ρ (r z)
  have hr : 1 < ρ := by linarith
  have hf : ContinuousOn F (Ici u) := continuousOn_id.sub
    ((e.flight_continuous t hr).comp h.cont (fun z hz => (h.region z hz).1))
  have hh : F s ≤ F u := by
    apply Density.anti hs (hf.mono Icc_subset_Ici_self)
    intro z hz hz'
    have hw := (h.region z hz.1.le).1
    have hg := (e.speed_bounds hw).1
    have ha := e.A_pos hw.le
    have ht := h.pos
    have hr' := zero_lt_one.trans hw
    refine ⟨_,(hasDerivAt_id' z).fun_sub ((e.dflight hr hw).comp z (h.ode z hz.1 hz')),?_⟩
    rw [speed,Exterior.Dcore,Exterior.potential,jac]
    split
    · field_simp
      nlinarith
    field_simp
    linarith
  unfold F at hh
  rw [h.top] at hh
  linarith only [hh,e.flight_nonneg h.pos (by norm_num : (1:ℝ) < 101/100) hρ]

theorem weight_flight (h : Core e t u r) (hρ : 101/100 ≤ ρ) (hs : u ≤ s) :
    Density.weight s ≤ 2*u^2 + 2*Density.weight (e.flight t ρ (r s)) := by
  have hu := flight_comparison h hρ hs
  have hp := h.start.1.trans_le hs
  have hw := pow_le_pow_left₀ hp.le hu 2
  unfold Density.weight
  rcases le_total 1 ((e.flight t ρ (r s))^2) with hh|hh
  · rw [min_eq_left hh]
    exact (min_le_left _ _).trans (by nlinarith)
  rw [min_eq_right hh]
  exact (min_le_right _ _).trans (by nlinarith only [hw,sq_nonneg (u-e.flight t ρ (r s))])

/-- Change of variables on any finite portion of the mixed path. -/
theorem change (h : Core e t u r) (hs : u ≤ s) (hb : s ≤ b)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 1)) :
    (∫ z in Ioc s b, f (r z)*speed e t r z) = ∫ x in r b..r s, f x := by
  let F (x : ℝ) := ∫ z in x..r s, f z
  have hd {x : ℝ} (hx : 1 < x) : HasDerivAt F (-f x) x :=
    intervalIntegral.integral_hasDerivAt_left
      (hf.mono (ordConnected_Ioi.uIcc_subset hx (h.region s hs).1)).intervalIntegrable
      (hf.stronglyMeasurableAtFilter isOpen_Ioi x hx)
      (isOpen_Ioi.continuousOn_iff.mp hf hx)
  let G (z : ℝ) := f (r z) * speed e t r z
  have hc : ContinuousOn (fun z => F (r z)) (Ici u) :=
    fun z hz => (hd (h.region _ hz).1).continuousAt.comp_continuousWithinAt (h.cont z hz)
  have hi : IntegrableOn G (Ioc s b) := by
    have hm := (hf.comp h.cont (fun z hz => (h.region z hz).1)).mono
      (show Icc s b ⊆ Ici u from fun _ hz => hs.trans hz.1)
    exact IntegrableOn.continuousOn_mul_of_subset hm
      ((h.exact_mass hs).1.mono_set Ioc_subset_Ioi_self) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have he {l w : ℝ} (hl : s ≤ l) (hw : w ≤ b) (hlw : l ≤ w) (hc' : w ≤ 1 ∨ 1 ≤ l) :
      (∫ z in Ioc l w, G z) = F (r w) - F (r l) := by
    rw [← intervalIntegral.integral_of_le hlw]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlw
      (hc.mono (fun _ hz => hs.trans (hl.trans hz.1))) _
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hlw).mpr (hi.mono_set (Ioc_subset_Ioc hl hw)))
    intro z hz
    have hp := (hs.trans hl).trans_lt hz.1
    have hne : z ≠ 1 := by rcases hc' with ha|ha <;> linarith [hz.1,hz.2]
    apply ((hd (h.region _ hp.le).1).comp z (h.ode z hp hne)).congr_deriv
    exact neg_mul_neg _ _
  have hx : (∫ z in Ioc s b, G z) = F (r b) - F (r s) := by
    rcases le_total b 1 with hz|hz
    · exact he le_rfl le_rfl hb (.inl hz)
    rcases le_total 1 s with hv|hv
    · exact he le_rfl le_rfl hb (.inr hv)
    rw [← Ioc_union_Ioc_eq_Ioc hv hz,setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))) measurableSet_Ioc
      (hi.mono_set (Ioc_subset_Ioc le_rfl hz)) (hi.mono_set (Ioc_subset_Ioc hv le_rfl)),
      he le_rfl hz hv (.inl le_rfl),he hv le_rfl hz (.inr le_rfl)]
    ring
  simpa only [F,G,intervalIntegral.integral_same,sub_zero] using hx

theorem flight_mean_cost (ht : 0 < t) (hx : 1 < x) (hxy : x ≤ y) (hy : y ≤ ρ) :
    (∫ z in x..y, Density.weight (e.flight t ρ z)) ≤
      36 * ∫ k in (1:ℝ)..2, window e t ρ x y k := by
  have hρ := (hx.trans_le hxy).trans_le hy
  have hc := clipped_cont e t hx hρ
  let f (k r : ℝ) := sin (k*e.flight t ρ (max x r))^2
  have hf : Continuous (Function.uncurry f) := by
    simp only [f, Function.uncurry_def]
    exact (Real.continuous_sin.comp (continuous_fst.mul (hc.comp continuous_snd))).pow 2
  have hh : Continuous (fun r => ∫ k in (1:ℝ)..2, f k r) := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    simp only [f, Function.uncurry_def]
    exact (Real.continuous_sin.comp (continuous_snd.mul (hc.comp continuous_fst))).pow 2
  have he : (∫ k in (1:ℝ)..2, window e t ρ x y k) =
      (∫ r in x..y, ∫ k in (1:ℝ)..2, f k r) :=
    intervalIntegral_intervalIntegral_swap
      ((hf.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
  have hi := weight_cont.comp_continuousOn ((e.flight_continuous t hρ).mono
    (show Icc x y ⊆ Ioi 1 from fun _ hz => hx.trans_le hz.1))
  rw [he,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_mono_on hxy (hi.intervalIntegrable_of_Icc hxy)
    ((hh.const_mul _).intervalIntegrable _ _)
  intro z hz
  simp only [f,max_eq_right hz.1,Function.comp_apply,Density.weight]
  linarith only [sin_average (e.flight_nonneg ht (hx.trans_le hz.1) (hz.2.trans hy))]

theorem budget_bound (h : Core e t u r) (hρ : 101/100 ≤ ρ)
    (K : ℝ) (hw : ∀ x ∈ Ioc (1:ℝ) (101/100),
      (∫ k in (1:ℝ)..2, window e t ρ x (101/100) k) ≤ K) :
    budget u (speed e t r) ≤ 2*u^2 + 72*K := by
  let f (x : ℝ) := 2*u^2 + 2*Density.weight (e.flight t ρ x)
  have hc : ContinuousOn f (Ioi 1) := continuousOn_const.add (continuousOn_const.mul
    (weight_cont.comp_continuousOn (e.flight_continuous _ (by linarith))))
  have hl := intervalIntegral_tendsto_integral_Ioi u (weighted_integrable h) tendsto_id
  apply le_of_tendsto hl
  filter_upwards [eventually_ge_atTop u] with s hs
  rw [id_eq,intervalIntegral.integral_of_le hs]
  have hp := h.region s hs
  have hi := IntegrableOn.continuousOn_mul_of_subset
    ((hc.comp h.cont (fun z hz => (h.region z hz).1)).mono (show Icc u s ⊆ Ici u from Icc_subset_Ici_self))
    ((h.exact_mass le_rfl).1.mono_set Ioc_subset_Ioi_self)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  refine (setIntegral_mono_on ((weighted_integrable h).mono_set Ioc_subset_Ioi_self)
    hi measurableSet_Ioc ?_).trans ?_
  · intro z hz
    exact mul_le_mul_of_nonneg_right (weight_flight h hρ hz.1.le) (h.speed_pos hz.1.le).le
  change (∫ z in Ioc u s, f (r z)*speed e t r z) ≤ _
  rw [change h le_rfl hs hc,h.top]
  have hf := (weight_cont.comp_continuousOn ((e.flight_continuous t (by linarith : 1 < ρ)).mono
    (show Icc (r s) (101/100) ⊆ Ioi 1 from fun _ hz => hp.1.trans_le hz.1))).intervalIntegrable_of_Icc hp.2 (μ := volume)
  simp only [Function.comp_def] at hf
  unfold f
  rw [intervalIntegral.integral_add intervalIntegrable_const (hf.const_mul _),
    intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_const_mul]
  linarith only [flight_mean_cost (e := e) h.pos hp.1 hp.2 hρ,hw _ hp,
    mul_le_mul_of_nonneg_right hp.1.le (sq_nonneg u),sq_nonneg u]

end HawkingRadiation.Inner
