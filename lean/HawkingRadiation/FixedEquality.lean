import HawkingRadiation.FixedEqualityStress

/-! # Rigidity of the physical pressure and tangential saturation

The moving-cut pressure floor anchors the comparison primitive from
below. The mean-value theorem supplies a dilute point in the vacuum
part of the limiting geometry, anchoring it from above. Its entire
increase, including the stress residual, vanishes.
-/

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Stability HawkingRadiation.Uniform

namespace Fixed

variable [Calibration] {e j : Exterior} {a b θ ρ r : ℝ}

theorem weight_mem (r : ℝ) : W r ∈ Icc (0:ℝ) 1 := by
  have hp : 0 < L r := Layer.L_pos _ _ (by norm_num)
  have hc := mem r
  have hl := length_cap hc
  change L r ≤ 2 at hl
  exact ⟨mul_nonneg hc.1 (sq_nonneg _), (mul_le_mul hc.2
    (pow_le_pow_left₀ hp.le hl 2) (sq_nonneg _) (by norm_num)).trans (by norm_num)⟩

omit [Calibration] in
theorem dilute (e : Exterior) (hρ : 60 ≤ ρ) (hθ : 0 < θ)
    (hu : e.M ρ - e.M (ρ-1) ≤ 2*θ) :
    ∃ r ∈ Ioo (ρ-1) ρ, B e r ≤ 2*θ*ρ^2 := by
  have hr : 1 < ρ-1 := by linarith
  obtain ⟨r,hr',hh⟩ := exists_hasDerivAt_eq_slope e.M (fun t => 2*e.E t)
    (show ρ-1 < ρ by linarith)
    (fun _ hx => (e.dM (hr.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => e.dM (hr.trans hx.1))
  rw [sub_sub_cancel,div_one] at hh
  have hp := hr.trans hr'.1
  have hq := (e.Q_le hp.le).trans (hh.le.trans hu)
  have ht := mul_le_mul_of_nonneg_left hq (sq_nonneg r)
  refine ⟨r,hr',?_⟩
  unfold B Exterior.W
  exact (mul_le_mul_of_nonneg_left ht (e.A_pos hp.le).le).trans
    ((mul_le_of_le_one_left (by positivity) (e.lapse_le_one hp.le)).trans
      (by rw [mul_comm _ (2*θ)]; gcongr; linarith [hr'.2]))

theorem Close.stress (h : Close e j a ρ θ) (hρ : 60 ≤ ρ) (ha : a ≤ 101/100)
    (hp : (1-θ)*e.A a ≤ B e a)
    (hv : ∀ r ∈ Icc a ρ, |j.W r-W r| ≤ θ)
    (hu : e.M ρ - e.M (ρ-1) ≤ 2*θ) :
    (∀ r ∈ Icc a (ρ-1), |e.P r-P r| ≤ 70*θ*ρ^2) ∧
    ∀ x y, a ≤ x → y ≤ ρ-1 → x ≤ y → ∫ r in Icc x y, e.V r ≤ 70*θ*ρ^2 := by
  obtain ⟨r,hr,hb⟩ := dilute e hρ h.pos hu
  have hθ := h.pos
  have hr' : r ∈ Icc a ρ := ⟨by linarith [hr.1],hr.2.le⟩
  have ha' := left_mem_Icc.mpr (hr'.1.trans hr'.2)
  have hs : θ ≤ θ*ρ^2 := le_mul_of_one_le_right hθ.le (one_le_pow₀ h.right)
  have haB : B j a ≤ j.A a+θ := by
    have hh := (abs_le.mp (hv a ha')).2
    rw [(short_core ha).2.2] at hh
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hh (j.A_pos h.left.le).le,
      mul_le_of_le_one_left hθ.le (j.lapse_le_one h.left.le)]
  have hrB : -θ ≤ B j r := by
    have hh := (abs_le.mp (hv r hr')).1
    rw [(tail (by linarith only [(radius_mem (left_mem_Icc.mpr (by norm_num))).2,
      hr.1,hρ] : radius 0 ≤ r)).2.2] at hh
    have ht := h.left.le.trans hr'.1
    unfold B
    linarith only [mul_le_mul_of_nonneg_left hh (j.A_pos ht).le,
      mul_le_of_le_one_left hθ.le (j.lapse_le_one ht)]
  have hl : -(35*θ*ρ^2) ≤ primitive e j θ ρ a := by
    linarith only [hp,haB,hs,(abs_le.mp (h.lapse a ha')).1,
      (abs_le.mp (h.primitive_bound ha')).1,mul_le_of_le_one_right hθ.le (e.lapse_le_one h.left.le)]
  have hh : primitive e j θ ρ r ≤ 34*θ*ρ^2 + θ := by
    linarith only [(abs_le.mp (h.primitive_bound hr')).2,hb,hrB]
  have hw (x : ℝ) (hx : x ∈ Icc a (ρ-1)) :
      -(35*θ*ρ^2) ≤ primitive e j θ ρ x ∧ primitive e j θ ρ x ≤ 35*θ*ρ^2 := by
    have hi := hx.2.trans hr.1.le
    have hx' : x ∈ Icc a ρ := ⟨hx.1,hi.trans hr.2.le⟩
    exact ⟨hl.trans (h.primitive_mono ha' hx' hx.1),
      (h.primitive_mono hx' hr' hi).trans (by linarith only [hh,hs,hθ])⟩
  constructor
  · intro x hx
    have hx' : x ∈ Icc a ρ := ⟨hx.1,by linarith [hx.2]⟩
    have ht := h.left.trans_le hx.1
    have hx₀ := zero_lt_one.trans ht
    have hk : |B e x-B j x| ≤ 67*θ*ρ^2 := by
      have ht' := abs_le.mp (h.primitive_bound hx')
      rw [abs_le]
      constructor <;> linarith only [ht'.1,ht'.2,(hw x hx).1,(hw x hx).2]
    have hn : |e.A x*(e.W x-W x)| ≤ 69*θ*ρ^2 := by
      have heq : e.A x*(e.W x-W x) =
          B e x-B j x + (j.A x-e.A x)*W x + j.A x*(j.W x-W x) := by
        unfold B
        ring
      rw [heq]
      have h₁ : |(j.A x-e.A x)*W x| ≤ θ := by
        rw [abs_mul,abs_of_nonneg (weight_mem x).1,abs_sub_comm]
        exact (mul_le_of_le_one_right (abs_nonneg _) (weight_mem x).2).trans (h.lapse x hx')
      have h₂ : |j.A x*(j.W x-W x)| ≤ θ := by
        rw [abs_mul,abs_of_pos (j.A_pos ht.le)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (j.lapse_le_one ht.le)).trans (hv x hx')
      exact (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hk h₁))
        h₂).trans (by linarith only [hs]))
    have heq : e.P x-P x = -(e.W x-W x)/2/x^2 := by
      unfold P Exterior.W Exterior.Q
      field_simp
      ring
    rw [heq,abs_div,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2),
      abs_of_nonneg (sq_nonneg x)]
    refine (div_le_self (by positivity) (one_le_pow₀ ht.le)).trans ?_
    rw [abs_mul,abs_of_pos (e.A_pos ht.le)] at hn
    linarith only [hn,mul_le_mul_of_nonneg_right (h.floor x hx') (abs_nonneg (e.W x-W x)),
      hs,hθ]
  intro x y hx hy hxy
  exact (h.integral_le hx (by linarith) hxy).trans
    (by linarith only [(hw x ⟨hx,hxy.trans hy⟩).1,(hw y ⟨hx.trans hxy,hy⟩).2])

end Fixed

namespace ColdLimit

variable [Calibration] {e : ℕ → Exterior} (h : ColdLimit e atTop frameA frameM)
    {a b θ ρ ε : ℝ}

open Fixed

include h

theorem fixed_stress_bound (ha : 1 < a) (ha' : a ≤ 101/100) (hρ : 60 ≤ ρ) (hθ : 0 < θ) :
    ∀ᶠ n in atTop,
      (∀ r ∈ Icc a (ρ-1), |(e n).P r-P r| ≤ 70*θ*ρ^2) ∧
      ∀ x y, a ≤ x → y ≤ ρ-1 → x ≤ y → ∫ r in Icc x y, (e n).V r ≤ 70*θ*ρ^2 := by
  have h₁ := h.calibrated_reference
  have hm : 1/2 < frameA := by unfold frameA; linarith [(core_bounds frameL_mem).1]
  have hi := h₁.fixed_geometry (b := ρ) ha
  filter_upwards [h.offset_pos,h.pressure_floor hθ,h.reference_pressure hθ,
    h.offset_limit.eventually_lt_const (sub_pos.mpr ha),h.moving.eventually_const_lt hm,
    h.moving_fields hρ (half_pos hθ),
    Metric.tendstoUniformlyOn_iff.mp hi.1 _ (half_pos hθ),
    Metric.tendstoUniformlyOn_iff.mp hi.2.1 _ (half_pos hθ)]
    with n hp₀ hp hw ht hm' hv hA hM
  have ha₀ := (lt_sub_iff_add_lt'.mp ht).le
  have ha₁ : 1 ≤ 1+h.offset n := le_add_of_nonneg_right hp₀.le
  have hk (r : ℝ) (hr : r ∈ Icc a ρ) :=
    hv r (show r ∈ Icc (1+h.offset n) ρ from ⟨ha₀.trans hr.1,hr.2⟩)
  have hc' : Close (e n) (comparisonFamily (e n).τ) a ρ θ := by
    refine ⟨ha,by linarith,hθ,saturated _,?_,?_,?_⟩
    · intro r hr
      exact hm'.le.trans ((e n).lapse_mono ha₁ (ha.le.trans hr.1) (ha₀.trans hr.1))
    · intro r hr
      have hh := hA r hr
      rw [Real.dist_eq] at hh
      exact (abs_sub_le _ (A r) _).trans (by linarith only [hh,(hk r hr).1])
    intro r hr
    have hh := hM r hr
    rw [Real.dist_eq] at hh
    exact (abs_sub_le _ (M r) _).trans (by linarith only [hh,(hk r hr).2])
  apply hc'.stress hρ ha' (hp _ ⟨ha₀,ha'⟩) (fun _ hr => (hw _ (ha.le.trans hr.1)).le)
  have h₃ := (hk ρ ⟨by linarith,le_rfl⟩).2
  have h₄ := (hk (ρ-1) ⟨by linarith,by linarith⟩).2
  have hu := (radius_mem (left_mem_Icc.mpr (by norm_num))).2
  rw [(tail (by linarith : radius 0 ≤ ρ)).2.1] at h₃
  rw [(tail (by linarith : radius 0 ≤ ρ-1)).2.1] at h₄
  linarith only [(abs_lt.mp h₃).2,(abs_lt.mp h₄).1,hθ]

theorem fixed_stress (ha : 1 < a) (hε : 0 < ε) :
    ∀ᶠ n in atTop, (∀ r ∈ Icc a b, |(e n).P r-P r| < ε) ∧
      ∀ x y, a ≤ x → y ≤ b → x ≤ y → ∫ r in Icc x y, (e n).V r < ε := by
  let ρ := max 60 (b+1)
  have hρ : 60 ≤ ρ := le_max_left _ _
  have hρ' : b ≤ ρ-1 := le_sub_iff_add_le.mpr (le_max_right _ _)
  have hρ₀ : 0 < ρ := by linarith
  have hi : 1 < min a (101/100) := lt_min ha (by norm_num)
  let θ := ε/(140*ρ^2)
  have hθ : 0 < θ := by unfold θ; positivity
  have hh : 70*θ*ρ^2 < ε := by
    unfold θ
    field_simp
    linarith
  filter_upwards [h.fixed_stress_bound hi (min_le_right _ _) hρ hθ] with n hn
  exact ⟨fun _ hr => (hn.1 _ (Icc_subset_Icc (min_le_left _ _) hρ' hr)).trans_lt hh,
    fun _ _ hx hy hxy => (hn.2 _ _ ((min_le_left _ _).trans hx) (hy.trans hρ') hxy).trans_lt hh⟩

theorem fixed_pressure (ha : 1 < a) :
    TendstoUniformlyOn (fun n => (e n).P) Fixed.P atTop (Icc a b) := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [h.fixed_stress (b := b) ha hε] with n hn r hr
  rw [dist_comm,Real.dist_eq]
  exact hn.1 r hr

theorem fixed_saturation (ha : 1 < a) (hab : a ≤ b) :
    Tendsto (fun n => ∫ r in Icc a b, |(e n).E r-(e n).S r|) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.fixed_stress (b := b) ha hε] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg (fun _ => abs_nonneg _))]
  have heq : ∫ r in Icc a b, (e n).V r = 2*∫ r in Icc a b, |(e n).E r-(e n).S r| := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Icc
    intro x hx
    dsimp only
    rw [Exterior.V,abs_of_nonneg (sub_nonneg.mpr (le_trans (le_abs_self _)
      ((e n).tangential (ha.le.trans hx.1))))]
  linarith only [heq,hn.2 a b le_rfl le_rfl hab,hε]

end ColdLimit

end HawkingRadiation
