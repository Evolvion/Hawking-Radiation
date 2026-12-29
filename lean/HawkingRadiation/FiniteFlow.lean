import HawkingRadiation.HotFlow
import Mathlib.Topology.MetricSpace.Contracting

/-! A weighted Picard contraction gives a global solution on any compact
interval for continuous vector fields with a uniform Lipschitz bound. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology NNReal

theorem finite_ivp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b L : ℝ} (hab : a ≤ b) (hL : 0 < L) (y₀ : E) (F : ℝ → E → E)
    (hc : ∀ u : ℝ → E, ContinuousOn u (Icc a b) → ContinuousOn (fun t => F t (u t)) (Icc a b))
    (hl : ∀ t ∈ Icc a b, ∀ u v, ‖F t u - F t v‖ ≤ L*‖u-v‖) :
    ∃ y : ℝ → E, y a = y₀ ∧ ContinuousOn y (Icc a b) ∧
      ∀ t ∈ Ioo a b, HasDerivAt y (F t (y t)) t := by
  let c := 2*L
  have hc' : 0 < c := by unfold c; positivity
  let U (f : C(Icc a b,E)) (t : ℝ) := exp (c*t) • f (projIcc a b hab t)
  let H (f : C(Icc a b,E)) (t : ℝ) := F t (U f t)
  let Y (f : C(Icc a b,E)) (t : ℝ) := y₀ + ∫ r in a..t, H f r
  have ch (f : C(Icc a b,E)) : ContinuousOn (H f) (Icc a b) :=
    hc (U f) ((show Continuous (fun t => exp (c*t)) by fun_prop).smul
      (f.continuous.comp continuous_projIcc)).continuousOn
  have cy (f : C(Icc a b,E)) : ContinuousOn (Y f) (Icc a b) := by
    have hu := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := a) (b := b) (f := H f) (by rw [uIcc_of_le hab]; exact (ch f).integrableOn_Icc)
    rw [uIcc_of_le hab] at hu
    exact continuousOn_const.add hu
  let P (f : C(Icc a b,E)) : C(Icc a b,E) :=
    ⟨fun t => exp (-(c*t.val)) • Y f t.val,
      ((show Continuous (fun t => exp (-(c*t))) by fun_prop).continuousOn.smul (cy f)).domRestrict⟩
  have hi (f : C(Icc a b,E)) (t : Icc a b) : IntervalIntegrable (H f) volume a t :=
    ((ch f).mono (Icc_subset_Icc_right t.property.2)).intervalIntegrable_of_Icc t.property.1
  have hP : ContractingWith (1/2 : ℝ≥0) P := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun f g => ?_)⟩
    have : Nonempty (Icc a b) := ⟨⟨a,left_mem_Icc.mpr hab⟩⟩
    rw [ContinuousMap.dist_le_iff_of_nonempty]
    intro t
    let D := dist f g
    have hD : 0 ≤ D := dist_nonneg
    have hdiff : ‖Y f t - Y g t‖ ≤ ∫ r in a..t, exp (c*r)*(L*D) := by
      unfold Y
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub (hi f t) (hi g t)]
      refine intervalIntegral.norm_integral_le_of_norm_le t.property.1 (.of_forall ?_)
        ((show Continuous (fun r => exp (c*r)*(L*D)) by fun_prop).intervalIntegrable _ _)
      intro r hr
      have h := hl r ⟨hr.1.le,hr.2.trans t.property.2⟩ (U f r) (U g r)
      refine h.trans ?_
      unfold U
      rw [← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
      rw [← dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) hL.le
    rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_comp_mul_left exp hc'.ne',
      integral_exp,smul_eq_mul] at hdiff
    change dist (exp (-(c*t.val)) • Y f t) (exp (-(c*t.val)) • Y g t) ≤ _
    rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,exp_neg]
    norm_num
    apply (inv_mul_le_iff₀ (exp_pos _)).mpr
    refine hdiff.trans ?_
    change c⁻¹ * (exp (c*t.val)-exp (c*a))*(L*D) ≤ exp (c*t.val)*(1/2*D)
    unfold c
    field_simp
    linarith [mul_nonneg (exp_pos (2*L*a)).le hD]
  let f := hP.fixedPoint P
  have he (t : ℝ) (ht : t ∈ Icc a b) : U f t = Y f t := by
    have hh : exp (-(c*t)) • Y f t = f ⟨t,ht⟩ :=
      congrArg (fun z : C(Icc a b,E) => z ⟨t,ht⟩) hP.fixedPoint_isFixedPt
    unfold U
    rw [projIcc_of_mem hab ht,← hh,smul_smul,← exp_add,add_neg_cancel,exp_zero,one_smul]
  refine ⟨Y f, by simp [Y], cy f, ?_⟩
  intro t ht
  have hh := (ch f).mono Ioo_subset_Icc_self
  have hd := intervalIntegral.integral_hasDerivAt_right (hi f ⟨t,Ioo_subset_Icc_self ht⟩)
    (hh.stronglyMeasurableAtFilter isOpen_Ioo t ht) (hh.continuousAt (isOpen_Ioo.mem_nhds ht))
  refine (hd.const_add y₀).congr_deriv ?_
  exact congrArg (F t) (he t (Ioo_subset_Icc_self ht))

/-- Boundedness on a compact segment gives uniform Lipschitz control for
each complex frequency, including below the real axis. -/
theorem finite_wave {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (v : ℝ → ℝ)
    (hc : ContinuousOn v (Icc a b)) (hv : ∀ t ∈ Ioo a b, 0 ≤ v t) (k : ℂ) :
    ∃ p : LeadFlow a b k, p.v = v := by
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hp := (norm_nonneg _).trans (hV a (left_mem_Icc.mpr hab))
  let L := 1/a + 2*‖k‖*V
  let F (t : ℝ) (u : ℂ × ℂ) := (u.2/t, u.1/t + 2*Complex.I*k*v t*u.2)
  have hc' (u : ℝ → ℂ × ℂ) (hu : ContinuousOn u (Icc a b)) :
      ContinuousOn (fun t => F t (u t)) (Icc a b) := by
    have hn (t : ℝ) (ht : t ∈ Icc a b) : (t:ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ha.trans_le ht.1).ne'
    have hh := Complex.continuous_ofReal.continuousOn (s := Icc a b)
    exact (hu.snd.div hh hn).prodMk ((hu.fst.div hh hn).add
      ((continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hc)).mul hu.snd))
  have hl (t : ℝ) (ht : t ∈ Icc a b) (u w : ℂ × ℂ) :
      ‖F t u - F t w‖ ≤ L*‖u-w‖ := by
    have h₀ := ha.trans_le ht.1
    have hq (z : ℂ) (hz : ‖z‖ ≤ ‖u-w‖) : ‖z/t‖ ≤ (1/a)*‖u-w‖ := by
      rw [norm_div,Complex.norm_real,Real.norm_of_nonneg h₀.le,one_div,inv_mul_eq_div]
      exact (div_le_div_of_nonneg_right hz h₀.le).trans
        (div_le_div_of_nonneg_left (norm_nonneg _) ha ht.1)
    have hm : ‖2*Complex.I*k*v t*(u-w).2‖ ≤ 2*‖k‖*V*‖u-w‖ := by
      simp only [norm_mul,Complex.norm_I,Complex.norm_real,mul_one]
      rw [show ‖(2:ℂ)‖ = 2 by norm_num]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hV t ht) (by positivity))
        (norm_snd_le _) (norm_nonneg _) (by positivity)
    unfold L
    rw [Prod.norm_def,add_mul]
    apply max_le
    · change ‖u.2/t-w.2/t‖ ≤ _
      rw [← sub_div]
      exact (hq _ (norm_snd_le (u-w))).trans (le_add_of_nonneg_right (by positivity))
    · change ‖u.1/t+2*Complex.I*k*v t*u.2-(w.1/t+2*Complex.I*k*v t*w.2)‖ ≤ _
      rw [add_sub_add_comm,← sub_div,← mul_sub]
      exact (norm_add_le _ _).trans (add_le_add (hq _ (norm_fst_le (u-w))) hm)
  obtain ⟨y,hy,cy,dy⟩ := finite_ivp hab (show 0 < L by unfold L; positivity)
    ((1,0) : ℂ × ℂ) F hc' hl
  refine ⟨{ left := ha, order := hab, v := v, hv := hv
            a := fun x => (y x).1
            b := fun x => (y x).2
            ca := cy.fst, cb := cy.snd
            a₀ := by simp [hy]
            b₀ := by simp [hy]
            da := fun t ht => (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
              (dy t ht)
            db := fun t ht => (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt t
              (dy t ht) }, rfl⟩

end HawkingRadiation.Uniform
