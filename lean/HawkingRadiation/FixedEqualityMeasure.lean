import HawkingRadiation.FixedEquality
import Mathlib.MeasureTheory.Measure.Stieltjes

/-! # Weak convergence to the Stieltjes measure of the extremal mass

No regularity of the stress densities beyond the exterior equations
is used. The mass derivative first determines the energy of every
subinterval. Uniform continuity of the test then gives the full
measure statement.
-/

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Stability

variable {a b x y δ η ε : ℝ} {φ : ℝ → ℝ}

namespace Fixed
variable [Calibration]

private theorem witness :
    ∃ e : ℕ → Exterior, ColdLimit e atTop frameA frameM := by
  obtain ⟨τ,hτ⟩ := exists_seq_tendsto (α := ℝ) (𝓝[>] (0:ℝ))
  exact ⟨_,comparison_limit.comp hτ⟩

theorem mass_continuous (ha : 1 < a) : ContinuousOn M (Icc a b) := by
  obtain ⟨e,h⟩ := witness
  apply (h.fixed_geometry ha (b := b)).2.1.continuousOn
  exact Eventually.frequently (Eventually.of_forall fun n x hx =>
    ((e n).dM (ha.trans_le hx.1)).continuousAt.continuousWithinAt)

theorem mass_monotone : MonotoneOn M (Ici 1) := by
  obtain ⟨e,h⟩ := witness
  intro x hx y _ hxy
  change 1 ≤ x at hx
  rcases hxy.eq_or_lt with rfl|hxy
  · exact le_rfl
  rcases hx.eq_or_lt with rfl|hx
  · rw [(short_core (by norm_num : (1:ℝ) ≤ 101/100)).2.1]
    have ht := (h.fixed_geometry hxy (b := y)).2.1.tendsto_at ⟨le_rfl,le_rfl⟩
    norm_num
    exact ge_of_tendsto ht (Eventually.of_forall fun n => (e n).mass_ge_one hxy.le)
  have ht := (h.fixed_geometry hx (b := y)).2.1
  exact le_of_tendsto_of_tendsto' (ht.tendsto_at ⟨le_rfl,hxy.le⟩)
    (ht.tendsto_at ⟨hxy.le,le_rfl⟩)
    (fun n => (e n).mass_mono hx.le (hx.trans hxy).le hxy.le)

theorem extended_monotone : Monotone (fun r => M (max 1 r)/2) :=
  fun _ _ h => div_le_div_of_nonneg_right
    (mass_monotone (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl h)) (by norm_num)

/-- A primitive of the limiting energy, extended constantly below the horizon. -/
def energy : StieltjesFunction ℝ := extended_monotone.stieltjesFunction

theorem energy_value (hx : 1 < x) : energy x = M x/2 := by
  rw [energy,Monotone.stieltjesFunction_eq]
  apply rightLim_eq_of_tendsto
  have hh := (mass_continuous (b := x+1) hx x ⟨le_rfl,by linarith⟩).tendsto
  have hu : 𝓝[>] x ≤ 𝓝[Icc x (x+1)] x := by
    exact le_inf nhdsWithin_le_nhds (le_principal_iff.mpr (mem_of_superset
      (Ioo_mem_nhdsGT (by linarith : x < x+1)) Ioo_subset_Icc_self))
  apply ((hh.mono_left hu).div_const 2).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [max_eq_right (hx.le.trans (show x < r from hr).le)]

theorem energy_measure (ha : 1 < a) (hab : a ≤ b) :
    energy.measure.real (Ioc a b) = (M b-M a)/2 := by
  rw [Measure.real_def,StieltjesFunction.measure_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (energy.mono hab)),
    energy_value ha,energy_value (ha.trans_le hab),sub_div]

omit [Calibration] in
theorem test_error {μ : Measure ℝ} {u : ℝ → ℝ} {c : ℝ}
    (hxy : x ≤ y) (hi : IntervalIntegrable u μ x y)
    (hu : ∀ r ∈ Icc x y, 0 ≤ u r) (hc : ContinuousOn φ (Icc x y))
    (hf : ∀ r ∈ Icc x y, |φ r-c| ≤ δ) :
    |(∫ r in x..y, φ r*u r ∂μ) - c*(∫ r in x..y, u r ∂μ)| ≤
      δ*(∫ r in x..y, u r ∂μ) := by
  have hφ := hi.continuousOn_mul (show ContinuousOn φ (uIcc x y) by rwa [uIcc_of_le hxy])
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub hφ (hi.const_mul c),← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_integral_norm hxy).trans
    (intervalIntegral.integral_mono_on hxy (hφ.sub (hi.const_mul c)).norm (hi.const_mul δ) ?_)
  intro r hr
  rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (hu r hr)]
  exact mul_le_mul_of_nonneg_right (hf r hr) (hu r hr)

theorem test_error_limit (hxy : x ≤ y) (hc : ContinuousOn φ (Icc x y))
    (hf : ∀ r ∈ Icc x y, |φ r-φ x| ≤ δ) :
    |(∫ r in x..y, φ r ∂energy.measure) - φ x*energy.measure.real (Ioc x y)| ≤
      δ*energy.measure.real (Ioc x y) := by
  have hh := test_error (μ := energy.measure) (u := fun _ => 1) hxy
    intervalIntegrable_const (fun _ _ => zero_le_one) hc hf
  simpa only [mul_one,intervalIntegral.integral_of_le hxy,setIntegral_const,smul_eq_mul] using hh

end Fixed

namespace ColdLimit

open Fixed

variable [Calibration] {e : ℕ → Exterior} (h : ColdLimit e atTop frameA frameM)

omit [Calibration] in
theorem test_integrable (e : Exterior) (ha : 1 < a) (hab : a ≤ b)
    (hc : ContinuousOn φ (Icc a b)) :
    IntervalIntegrable (fun r => φ r*e.E r) volume a b :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    (IntegrableOn.continuousOn_mul hc (e.energy_interval ha hab).1 isCompact_Icc)

include h

theorem energy_window (ha : 1 < a) (hab : a ≤ b) :
    Tendsto (fun n => ∫ r in a..b, (e n).E r) atTop (𝓝 (energy.measure.real (Ioc a b))) := by
  have ht := (h.fixed_geometry (b := b) ha).2.1
  rw [energy_measure ha hab]
  apply (((ht.tendsto_at ⟨hab,le_rfl⟩).sub (ht.tendsto_at ⟨le_rfl,hab⟩)).div_const 2).congr'
  filter_upwards with n
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc,
    ((e n).energy_interval ha hab).2]

private theorem test_local (ha : 1 < a) (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (hf : ∀ r ∈ Icc a b, |φ r-φ a| ≤ δ) (hη : 0 < η) :
    ∀ᶠ n in atTop,
    |(∫ r in a..b, φ r*(e n).E r)-(∫ r in a..b, φ r ∂energy.measure)| ≤
      δ*((∫ r in a..b, (e n).E r)+energy.measure.real (Ioc a b))+η := by
  filter_upwards [Metric.tendsto_nhds.mp ((h.energy_window ha hab).const_mul (φ a))
    η hη] with n hn
  rw [Real.dist_eq] at hn
  have hh := test_error hab ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((e n).energy_interval ha hab).1) (fun _ hx => (e n).E_nonneg (ha.le.trans hx.1)) hc hf
  have hl := test_error_limit hab hc hf
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1,(abs_le.mp hh).2,(abs_le.mp hl).1,
    (abs_le.mp hl).2,(abs_lt.mp hn).1,(abs_lt.mp hn).2]

private theorem test_partition (ha : 1 < a) (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b))
    (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᶠ n in atTop,
    |(∫ r in a..b, φ r*(e n).E r)-(∫ r in a..b, φ r ∂energy.measure)| ≤
      δ*((∫ r in a..b, (e n).E r)+energy.measure.real (Ioc a b))+η := by
  obtain ⟨u,hu,hu'⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hc) δ hδ
  have step {x y : ℝ} (hx : a ≤ x) (hy : y ≤ b) (hxy : x ≤ y) (hd : y-x < u)
      {v : ℝ} (hv : 0 < v) :
      ∀ᶠ n in atTop,
      |(∫ r in x..y, φ r*(e n).E r)-(∫ r in x..y, φ r ∂energy.measure)| ≤
        δ*((∫ r in x..y, (e n).E r)+energy.measure.real (Ioc x y))+v := by
    refine h.test_local (ha.trans_le hx) hxy (hc.mono (Icc_subset_Icc hx hy)) ?_ hv
    intro r hr
    have hr' := hu' r (Icc_subset_Icc hx hy hr) x ⟨hx,hxy.trans hy⟩
      (by rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hr.1)]; linarith only [hd,hr.2])
    exact (Real.dist_eq _ _ ▸ hr'.le)
  suffices hh : ∀ (k : ℕ) (y : ℝ), a ≤ y → y ≤ b → y-a < k*(u/2) →
      ∀ v : ℝ, 0 < v → ∀ᶠ n in atTop,
        |(∫ r in a..y, φ r*(e n).E r)-(∫ r in a..y, φ r ∂energy.measure)| ≤
          δ*((∫ r in a..y, (e n).E r)+energy.measure.real (Ioc a y))+v by
    obtain ⟨k,hk⟩ := exists_nat_gt ((b-a)/(u/2))
    exact hh k b hab le_rfl ((div_lt_iff₀ (half_pos hu)).mp hk) η hη
  intro k
  induction k with
  | zero =>
    intro y hy _ hlen
    simp only [Nat.cast_zero,zero_mul] at hlen
    linarith
  | succ k ih =>
    intro y hy hy' hlen v hv
    by_cases hshort : y-a < u
    · exact step le_rfl hy' hy hshort hv
    let x := y-u/2
    have hx : a ≤ x := by unfold x; linarith
    have hxy : x ≤ y := by unfold x; linarith
    have hx' := hxy.trans hy'
    have h₁ : x-a < k*(u/2) := by
      rw [Nat.cast_succ] at hlen
      unfold x
      linarith
    filter_upwards [ih x hx hx' h₁ (v/2) (half_pos hv),
      step hx hy' hxy (by unfold x; linarith) (half_pos hv)] with n hl hr
    have hcx := hc.mono (Icc_subset_Icc le_rfl hx')
    have hcy := hc.mono (Icc_subset_Icc hx hy')
    have hv₁ := (intervalIntegrable_iff_integrableOn_Icc_of_le hx).mpr
      ((e n).energy_interval ha hx).1
    have hv₂ := (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr
      ((e n).energy_interval (ha.trans_le hx) hxy).1
    have hs₁ := test_integrable (e n) ha hx hcx
    have hs₂ := test_integrable (e n) (ha.trans_le hx) hxy hcy
    have hi₁ : IntervalIntegrable φ energy.measure a x :=
      hcx.intervalIntegrable_of_Icc hx
    have hi₂ : IntervalIntegrable φ energy.measure x y :=
      hcy.intervalIntegrable_of_Icc hxy
    rw [← intervalIntegral.integral_add_adjacent_intervals hs₁ hs₂,
      ← intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂,
      ← intervalIntegral.integral_add_adjacent_intervals hv₁ hv₂,
      add_sub_add_comm,energy_measure ha hy]
    rw [energy_measure ha hx] at hl
    rw [energy_measure (ha.trans_le hx) hxy] at hr
    exact (abs_add_le _ _).trans ((add_le_add hl hr).trans (by ring_nf; exact le_rfl))

theorem energy_test (ha : 1 < a) (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b)) :
    Tendsto (fun n => ∫ r in a..b, φ r*(e n).E r) atTop
      (𝓝 (∫ r in a..b, φ r ∂energy.measure)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let m := energy.measure.real (Ioc a b)
  have hm : 0 ≤ m := measureReal_nonneg
  let δ := (ε/2)/(2*m+1)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [h.test_partition ha hab hc hδ (half_pos hε),
    (h.energy_window ha hab).eventually_lt_const (show m < m+1 by linarith)] with n hn h₁
  rw [Real.dist_eq]
  refine hn.trans_lt ?_
  have h₀ : δ*(2*m+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  have hu := mul_lt_mul_of_pos_left h₁ hδ
  unfold m at h₀ hu
  linarith only [hu,h₀]

theorem tangential_test (ha : 1 < a) (hab : a ≤ b) (hc : ContinuousOn φ (Icc a b)) :
    Tendsto (fun n => ∫ r in a..b, φ r*(e n).S r) atTop
      (𝓝 (∫ r in a..b, φ r ∂energy.measure)) := by
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi (n) := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    ((e n).residual_integrable ha hab)
  have hz : Tendsto (fun n => ∫ r in a..b, (e n).V r) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [h.fixed_stress (b := b) ha hε] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (intervalIntegral.integral_nonneg hab
      (fun r hr => (e n).V_nonneg (ha.le.trans hr.1))),
      intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
    exact hn.2 a b le_rfl le_rfl hab
  have hv : Tendsto (fun n => ∫ r in a..b, φ r*(e n).V r) atTop (𝓝 0) := by
    have hu := hz.const_mul K
    rw [mul_zero] at hu
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
    filter_upwards with n
    have hh := test_error (c := 0) (δ := K) hab (hi n)
      (fun _ hx => (e n).V_nonneg (ha.le.trans hx.1)) hc (fun x hx => by
        simpa [Real.norm_eq_abs] using hK x hx)
    simpa only [zero_mul,sub_zero,Function.comp_apply] using hh
  have hh := (h.energy_test ha hab hc).sub (hv.div_const 2)
  rw [zero_div,sub_zero] at hh
  apply hh.congr'
  filter_upwards with n
  have hu := (hi n).continuousOn_mul (show ContinuousOn φ (uIcc a b) by rwa [uIcc_of_le hab])
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub
    (test_integrable (e n) ha hab hc) (hu.div_const 2)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [Exterior.V]
  ring

/-- Weak convergence against every compactly supported continuous test on
the open exterior. The target has mass (M(b)-M(a))/2 on (a,b]. -/
theorem fixed_measures (hc : Continuous φ) (hk : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 1) :
    Tendsto (fun n => ∫ r, φ r*(e n).E r) atTop (𝓝 (∫ r, φ r ∂energy.measure)) ∧
    Tendsto (fun n => ∫ r, φ r*(e n).S r) atTop (𝓝 (∫ r, φ r ∂energy.measure)) := by
  have hex : ∃ a b : ℝ, 1 < a ∧ a ≤ b ∧ tsupport φ ⊆ Ioc a b := by
    rcases (tsupport φ).eq_empty_or_nonempty with h₀|h₀
    · exact ⟨2,2,by norm_num,le_rfl,by rw [h₀]; exact empty_subset _⟩
    obtain ⟨m,hm,hl⟩ := hk.isCompact.exists_isMinOn h₀ continuousOn_id
    obtain ⟨b,hb⟩ := hk.isCompact.bddAbove
    obtain ⟨a,ha,ha'⟩ := exists_between (show 1 < m from hs hm)
    exact ⟨a,b,ha,ha'.le.trans (hb hm),fun _ hx => ⟨ha'.trans_le (hl hx),hb hx⟩⟩
  obtain ⟨a,b,ha,hab,hf⟩ := hex
  have hh (r : ℝ) (hr : r ∉ Ioc a b) : φ r = 0 := by
    by_contra h₀
    exact hr (hf (subset_closure (Function.mem_support.mpr h₀)))
  have ht := h.energy_test ha hab hc.continuousOn
  have hu := h.tangential_test ha hab hc.continuousOn
  have hφ := setIntegral_eq_integral_of_forall_compl_eq_zero (μ := energy.measure) hh
  rw [intervalIntegral.integral_of_le hab,hφ] at ht hu
  constructor
  · apply ht.congr'
    filter_upwards with n
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hh x hx,zero_mul]
  apply hu.congr'
  filter_upwards with n
  rw [intervalIntegral.integral_of_le hab]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by rw [hh x hx,zero_mul]

end ColdLimit

namespace Fixed
variable [Calibration]

/-- The clamped inverse gives the original parametric solution throughout
the shell, including both one-sided joins. -/
theorem layer_fields {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/4)) :
    A (radius c) = Layer.lapse frameL c ∧
    f (radius c) = Layer.f frameL c ∧
    P (radius c) = -Layer.Q frameL c/2 := by
  have hx : 0 < Support.X frameL c := by linarith [(Support.X_mem frameL_mem hc).1]
  have hl := Layer.L_pos frameL c (by norm_num : (0:ℝ) < 2)
  simp only [A,f,P,M,W,L,layer_charge hc,Layer.f,Layer.Q,true_and]
  unfold radius Layer.radius
  constructor <;> field_simp
  ring

theorem core_fields (hx : 1 < x) (h : x ≤ radius (1/4)) :
    A x = frameA ∧ f x = (1-1/x)^2 ∧ P x = -1/(2*x^2) := by
  have hp := zero_lt_one.trans hx
  obtain ⟨ha,hm,hw⟩ := core h
  simp only [ha,f,hm,P,hw,true_and]
  constructor <;> field_simp
  ring

theorem tail_fields (h : radius 0 ≤ x) :
    A x = 1 ∧ f x = 1-frameM/x ∧ P x = 0 := by
  obtain ⟨ha,hm,hw⟩ := tail h
  simp [ha,f,hm,P,hw]

end Fixed

theorem Exterior.stress_integrable (e : Exterior) (ha : 1 < a) (hab : a ≤ b) :
    IntegrableOn (fun x => |e.E x-e.S x|) (Icc a b) := by
  have hh : (fun x => |e.E x-e.S x|) = fun x => |e.V x/2| := by
    funext x
    unfold Exterior.V
    congr 1
    ring
  rw [hh]
  exact ((e.residual_integrable ha hab).div_const 2).abs

/-- Uniform geometric convergence, local saturation and weak convergence
of both matter measures to the Stieltjes measure of half the mass. -/
def Fixed.Convergence [Calibration] (e : ℕ → Exterior) : Prop :=
    (∀ a b : ℝ, 1 < a → a ≤ b →
      TendstoUniformlyOn (fun n => (e n).M) Fixed.M atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n => (e n).A) Fixed.A atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n => (e n).f) Fixed.f atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n => (e n).g) Fixed.g atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n => (e n).P) Fixed.P atTop (Icc a b) ∧
      Tendsto (fun n => ∫ r in Icc a b, |(e n).E r-(e n).S r|) atTop (𝓝 0)) ∧
    (∀ φ : ℝ → ℝ, Continuous φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 1 →
      Tendsto (fun n => ∫ r, φ r*(e n).E r) atTop (𝓝 (∫ r, φ r ∂Fixed.energy.measure)) ∧
      Tendsto (fun n => ∫ r, φ r*(e n).S r) atTop (𝓝 (∫ r, φ r ∂Fixed.energy.measure)))

theorem ColdLimit.fixed_rigidity [Calibration] {e : ℕ → Exterior}
    (h : ColdLimit e atTop frameA frameM) : Fixed.Convergence e := by
  refine ⟨?_,fun _ => h.fixed_measures⟩
  intro a b ha hab
  obtain ⟨hA,hM,hf,hg⟩ := h.fixed_geometry ha (b := b)
  exact ⟨hM,hA,hf,hg,h.fixed_pressure ha,h.fixed_saturation ha hab⟩

/-- Rigidity at equality of a supporting inequality on the closed interval. -/
theorem ColdLimit.support_rigidity {e : ℕ → Exterior} {A μ l : ℝ}
    (h : ColdLimit e atTop A μ) (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (he : slack l μ A = 0) :
    A = core l ∧ μ = mass l ∧ @Fixed.Convergence ⟨l,hl⟩ e := by
  let _ : Calibration := ⟨l,hl⟩
  have hc : slack frameL μ A = 0 := he
  obtain ⟨h₁,h₂⟩ := h.contact_pair hc
  refine ⟨h₁,h₂,?_⟩
  rw [h₁,h₂] at h
  exact h.fixed_rigidity

/-- Fixed-radius rigidity for sharp cold sequences at the minimizing slope. -/
theorem Cold.fixed_rigidity {e : ℕ → Exterior} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) :
    @Fixed.Convergence optimalCalibration e := by
  have hc : ColdLimit e atTop frameA frameM := h.optimal_limit he
  exact hc.fixed_rigidity

end HawkingRadiation
