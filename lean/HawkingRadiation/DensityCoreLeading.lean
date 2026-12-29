import HawkingRadiation.DensityCoreMass
import HawkingRadiation.DensityReturn

/-! # Exact leading term of the reference integral -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

open Throat

private def joint (k s : ℝ) :=
  2 * ((1-cos (2*k*s))*W s) * HawkingRadiation.weight k

private theorem joint_s (k : ℝ) :
    (∫ s in Ioi 0, joint k s) = loss k * HawkingRadiation.weight k := by
  unfold joint loss
  rw [integral_mul_const,integral_const_mul]

private theorem joint_k (s : ℝ) :
    (∫ k in Ioi 0, joint k s) = 2*phaseMean s*W s := by
  rw [phase_formula,← integral_const_mul,← integral_mul_const]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro k _
  unfold joint
  ring

private theorem joint_integrable :
    Integrable (Function.uncurry joint)
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hm : Measurable (Function.uncurry joint) := by
    unfold Function.uncurry joint HawkingRadiation.weight Spectrum.p W
    fun_prop
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hh : 0 < loss k := by rw [loss_eq hk]; have := Spectrum.b_pos hk; positivity
    apply Integrable.of_integral_ne_zero
    exact (joint_s k).trans_ne (mul_pos hh (weight_pos hk)).ne'
  apply loss_weight_integrable.integrable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [← joint_s]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  have hw := W_pos hs
  have hp := weight_pos hk
  have hh := sub_nonneg.mpr (cos_le_one (2*k*s))
  exact (Real.norm_of_nonneg (show 0 ≤ joint k s by unfold joint; positivity)).symm

theorem leading_integrable : IntegrableOn (fun s => 2*phaseMean s*W s) (Ioi 0) :=
  joint_integrable.integral_prod_right.congr (Eventually.of_forall joint_k)

theorem leading_integral :
    (∫ s in Ioi 0, 2*phaseMean s*W s) = 12*π - 2*Support.seriesMoment := by
  simp_rw [← joint_k]
  rw [← integral_integral_swap joint_integrable]
  simp_rw [joint_s]
  exact average_loss

def baseline (f : Exterior) (t s : ℝ) :=
  t/alpha f * (2*phaseMean s*W s)

def kernelBound := 2+2*Spectrum.meanSquare

theorem kernelBound_pos : 0 < kernelBound := phase_kernel.positive

variable {f : Exterior} {t v s B a m : ℝ} {R : ℝ → ℝ}

theorem baseline_integrable (f : Exterior) (t : ℝ) :
    IntegrableOn (baseline f t) (Ioi 0) := leading_integrable.const_mul _

theorem baseline_eq (f : Exterior) (t : ℝ) :
    (∫ s in Ioi 0, baseline f t s) = leading f t := by
  unfold baseline leading
  rw [integral_const_mul,leading_integral]
  ring

theorem baseline_small (ht : 0 < t) (hv : 0 < v) (hv' : v ≤ B*t)
    (ha : 0 < a) (ha' : a ≤ alpha f) :
    |(∫ s in Ioi v, baseline f t s) - leading f t| ≤ (10*kernelBound*B/a)*t^2 := by
  have hp := alpha_pos f
  have hk := kernelBound_pos
  have hl := (baseline_integrable f t).mono_set (show Ioc (0:ℝ) v ⊆ Ioi 0 from Ioc_subset_Ioi_self)
  have hr := (baseline_integrable f t).mono_set (Ioi_subset_Ioi hv.le)
  have he : (∫ s in Ioc 0 v, baseline f t s) + (∫ s in Ioi v, baseline f t s) =
      leading f t := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hl hr,
      Ioc_union_Ioi_eq_Ioi hv.le,baseline_eq]
  rw [show (∫ s in Ioi v, baseline f t s) - leading f t =
     -(∫ s in Ioc 0 v, baseline f t s) by linarith only [he],abs_neg]
  have hz : 0 ≤ ∫ s in Ioc 0 v, baseline f t s := by
    apply setIntegral_nonneg measurableSet_Ioc
    intro x hx
    have := W_pos hx.1
    have := (phase_kernel.bound x).1
    unfold baseline
    positivity
  rw [abs_of_nonneg hz]
  have hu : (∫ s in Ioc 0 v, baseline f t s) ≤ ∫ _s in Ioc 0 v, t/a*(10*kernelBound) := by
    apply setIntegral_mono_on hl (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    intro x hx
    have hx' := hx.1
    have hh : phaseMean x ≤ kernelBound*x^2 :=
      (phase_kernel.bound _).2.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hk.le)
    have hw := W_pos hx'
    have h₀ := (phase_kernel.bound x).1
    refine mul_le_mul (div_le_div_of_nonneg_left ht.le ha ha') ?_ (by positivity) (by positivity)
    apply (mul_le_mul (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))
      (W_upper hx') hw.le (by positivity)).trans
    field_simp
    norm_num
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hv.le,sub_zero,smul_eq_mul] at hu
  exact hu.trans ((mul_le_mul_of_nonneg_right hv' (by positivity)).trans_eq (by ring))

private theorem W_lip {x z : ℝ} (hm : 0 < m) (hs : 0 < s) (hx : m*s ≤ x)
    (hz : m*s ≤ z) :
    |W x-W z| ≤ 41/(m*s)^3 * |x-z| := by
  have h₁ := mul_pos hm hs
  have h₂ := h₁.trans_le hx
  have h₃ := h₁.trans_le hz
  have h (u : ℝ) (hu : m*s ≤ u) : 41/u^3 ≤ 41/(m*s)^3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ h₁.le hu 3)
  rw [abs_le]
  constructor
  · rw [neg_le,neg_sub]
    exact (W_diff h₂ h₃ (abs_nonneg _) (le_abs_self _)).trans
      (mul_le_mul_of_nonneg_right (h _ hz) (abs_nonneg _))
  rw [abs_sub_comm x z]
  exact (W_diff h₃ h₂ (abs_nonneg _) (le_abs_self _)).trans
    (mul_le_mul_of_nonneg_right (h _ hx) (abs_nonneg _))

private def moveCost (a B : ℝ) := 100/a+B+6*B/a

private theorem moveCost_pos (ha : 0 < a) (hb : 0 < B) : 0 < moveCost a B := by
  unfold moveCost; positivity

theorem Core.displacement (h : Core f t v R) (hf : RN f)
    (ha : 0 < a) (ha' : a ≤ alpha f) (hb : 1 ≤ B) (hv : v ≤ B*t) (hs : v ≤ s) :
    |y f (R s)-s| ≤ moveCost a B * t * (1+s) := by
  have ht := h.pos
  have hs' := h.start.1.trans_le hs
  have hb' := zero_lt_one.trans_le hb
  have hk := moveCost_pos ha hb'
  have hu : y f (101/100) ≤ 100/a*t := by
    refine (hf.start h.scale).2.trans ?_
    exact (div_le_div_of_nonneg_left (by positivity) ha ha').trans_eq (by ring)
  have hl := y_pos f (show (1:ℝ) < 101/100 by norm_num)
  have hx := h.region 1 h.start.2
  have hc : 0 ≤ s - v := sub_nonneg.mpr hs
  have hp := zero_lt_one.trans hx.1
  have hr : R 1 - 1 ≤ 2*B*t/a := (h.switch_bound hf hb hv).trans
    (div_le_div_of_nonneg_left (by positivity) ha ha')
  have hy : 1-1/(R 1)^2 ≤ 6*B/a*t := by
    calc 1-1/(R 1)^2
      _ ≤ (R 1)^2-1 := by
        field_simp
        nlinarith only [sq_nonneg ((R 1)^2-1)]
      _ ≤ 3*(R 1 - 1) := by nlinarith [hx.1,hx.2]
      _ ≤ 6*B/a*t := by field_simp at hr ⊢; linarith only [hr]
  have hw : y f (101/100)+(s-v)/(R 1)^2 ≤ y f (R s) ∧
      y f (R s) ≤ y f (101/100)+(s-v) := by
    rcases le_total 1 s with hw|hw
    · exact h.charged_bounds hf.toCharged hw
    have hh : y f (R s) - s = y f (R v) - v := by
      have hd (x : ℝ) (hx : x ∈ Ioo v s) (hx' : x ≠ 1) :
          HasDerivAt (fun z => y f (R z)-z) 0 x := by
        have hR := h.region x hx.1.le
        apply ((h.dy hx.1 hx').fun_sub (hasDerivAt_id' x)).congr_deriv
        rw [hf.charge _ hR,div_self (L_pos f hR.1).ne',jac,ite_eq_left (hx.2.le.trans hw)]
        norm_num
      have hg := (h.cy.sub (continuousOn_id' _)).mono (show Icc v s ⊆ Ici v from Icc_subset_Ici_self)
      have h₁ := Density.anti hs hg (fun x hx hx' => ⟨_,hd x hx hx',le_rfl⟩)
      have h₂ := Density.anti hs hg.neg (fun x hx hx' => ⟨_,(hd x hx hx').neg,by norm_num⟩)
      exact h₁.antisymm (neg_le_neg_iff.mp h₂)
    rw [h.top] at hh
    exact ⟨by linarith only [hh,div_le_self hc (one_le_pow₀ (n := 2) hx.1.le)],
      by linarith only [hh]⟩
  have h₁ : 6*B/a ≤ moveCost a B := by unfold moveCost; linarith [show 0 < 100/a by positivity]
  have h₂ : B ≤ moveCost a B := by unfold moveCost; linarith [show 0 < 100/a by positivity, show 0 < 6*B/a by positivity]
  have h₃ : 100/a ≤ moveCost a B := by unfold moveCost; linarith [show 0 < 6*B/a by positivity]
  have h₄ : s-v-(s-v)/(R 1)^2 ≤ moveCost a B * t * s := by
    have hg := mul_le_mul_of_nonneg_right
      (hy.trans (mul_le_mul_of_nonneg_right h₁ ht.le)) hc
    rw [sub_mul,one_mul,one_div,inv_mul_eq_div] at hg
    exact hg.trans (mul_le_mul_of_nonneg_left (sub_le_self _ h.start.1.le) (by positivity))
  rw [abs_le]
  exact ⟨by linarith only [hw.1,h₄,hl,hv,mul_le_mul_of_nonneg_right h₂ ht.le],
    by linarith only [hw.2,hu,h.start.1,mul_le_mul_of_nonneg_right h₃ ht.le, mul_nonneg (mul_nonneg hk.le ht.le) hs'.le]⟩

def pointCost (a m B : ℝ) :=
  35/(a*m^3)+41/m^3 * moveCost a B

private theorem pointCost_pos (ha : 0 < a) (hm : 0 < m) (hb : 0 < B) :
    0 < pointCost a m B := by
  have := moveCost_pos ha hb
  unfold pointCost; positivity

private theorem cubic_jac (h : Core f t v R) (hs : v ≤ s) :
    |cubic (R s-1)*jac R s-1| ≤ 7*(R s-1) := by
  have hx := h.region s hs
  have hp := zero_lt_one.trans hx.1
  unfold cubic jac
  rw [add_sub_cancel]
  split
  · rw [mul_one,abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hx.1.le))]
    have hh : (R s)^2 + R s + 1 ≤ 7 := by nlinarith [hx.2]
    linarith only [mul_le_mul_of_nonneg_right hh (sub_nonneg.mpr hx.1.le)]
  rw [show (R s)^3 * (1/(R s)^2) = R s by field_simp, abs_of_nonneg
    (sub_nonneg.mpr hx.1.le)]
  linarith [hx.1]

private theorem weighted_W (h : Core f t v R) (hf : RN f)
    (ha : 0 < a) (ha' : a ≤ alpha f) (hb : 1 ≤ B) (hv : v ≤ B*t)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : m*v ≤ y f (101/100)) (hs : v ≤ s) :
    |cubic (R s-1) * jac R s * W (y f (R s)) - W s| ≤
      t * (pointCost a m B/s^3 + pointCost a m B/s^2) := by
  have hp := alpha_pos f
  have ht := h.pos
  have hs' := h.start.1.trans_le hs
  have hb' := zero_lt_one.trans_le hb
  have hm' := hm.1
  have hy := h.y_lower hf.toCharged hm.2 h₀ hs
  have hz := (mul_pos hm' hs').trans_le hy
  have hw := W_pos hz
  have h₁ : |(cubic (R s-1)*jac R s-1)*W (y f (R s))| ≤ t*(35/(a*m^3)/s^3) := by
    have hu := h.rn_tail hf hm h₀ hs
    rw [(h.exact_mass hs).2] at hu
    have hk : R s-1 ≤ t/(a*(m*s)) := hu.trans
      (div_le_div_of_nonneg_left ht.le (by positivity)
        (mul_le_mul_of_nonneg_right ha' (by positivity)))
    rw [abs_mul,abs_of_pos hw]
    apply (mul_le_mul ((cubic_jac h hs).trans (mul_le_mul_of_nonneg_left hk (by norm_num)))
      ((W_upper hz).trans (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_left₀ (by positivity) hy 2))) hw.le (by positivity)).trans
    apply le_of_eq
    field_simp
    ring
  have h₂ : |W (y f (R s))-W s| ≤ t *
      ((41/m^3 * moveCost a B)/s^3 + (41/m^3 * moveCost a B)/s^2) := by
    have hx : m*s ≤ s := mul_le_of_le_one_left hs'.le (by linarith [hm.2])
    apply (W_lip hm' hs' hy hx).trans
    apply (mul_le_mul_of_nonneg_left (h.displacement hf ha ha' hb hv hs)
      (by positivity : 0 ≤ 41/(m*s)^3)).trans
    apply le_of_eq
    field_simp
  rw [show cubic (R s-1) * jac R s * W (y f (R s)) - W s =
    (cubic (R s-1)*jac R s-1)*W (y f (R s)) + (W (y f (R s)) - W s) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans ?_)
  unfold pointCost
  have hh : 0 ≤ t * (35/(a*m^3)/s^2) := by positivity
  rw [add_div,add_div]
  linarith only [hh]

theorem Core.reference_term (h : Core f t v R) (hf : RN f)
    (ha : 0 < a) (ha' : a ≤ alpha f) (hb : 1 ≤ B) (hv : v ≤ B*t)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : m*v ≤ y f (101/100)) (hs : v ≤ s) :
    |term phaseMean (speed f t R) s - baseline f t s| ≤
      2*kernelBound/a*t^2 * bound (pointCost a m B) (pointCost a m B) 0 s := by
  have hp := alpha_pos f
  have ht := h.pos
  have hh := (phase_kernel.bound s).1
  have hk := kernelBound_pos
  have hw := weight_nonneg s
  rw [term,baseline,(h.exact_mass hs).2,h.speed_eq hs,hf.lapse _ (h.region s hs),
    show 2*phaseMean s*cubic (R s-1)*(t * W (y f (R s))*jac R s / alpha f) -
      t/alpha f*(2*phaseMean s*W s) = t/alpha f*(2*phaseMean s)*
      (cubic (R s-1) * jac R s * W (y f (R s)) - W s) by ring,abs_mul,
      abs_of_nonneg (show 0 ≤ t/alpha f*(2*phaseMean s) by positivity)]
  have hu : t/alpha f*(2*phaseMean s) ≤ t/a*(2*(kernelBound*weight s)) :=
    mul_le_mul (div_le_div_of_nonneg_left ht.le ha ha')
      (mul_le_mul_of_nonneg_left (phase_kernel.bound s).2 (by norm_num)) (by positivity)
      (by positivity)
  refine (mul_le_mul hu (weighted_W h hf ha ha' hb hv hm h₀ hs)
    (abs_nonneg _) (by positivity)).trans_eq ?_
  unfold bound
  ring

def firstCost (a m B : ℝ) :=
  6*kernelBound/a * pointCost a m B + 10*kernelBound*B/a

theorem firstCost_pos (ha : 0 < a) (hm : 0 < m) (hb : 0 < B) :
    0 < firstCost a m B := by
  have := pointCost_pos ha hm hb
  have := kernelBound_pos
  unfold firstCost; positivity

theorem Core.reference_first (h : Core f t v R) (hf : RN f)
    (ha : 0 < a) (ha' : a ≤ alpha f) (hb : 1 ≤ B) (hv : v ≤ B*t)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : m*v ≤ y f (101/100)) (htv : t ≤ v) :
    |power v phaseMean (speed f t R) - leading f t| ≤ firstCost a m B * t^2 * scaleLog t := by
  have ht := h.pos
  have hv' := h.start.1
  have hb' := zero_lt_one.trans_le hb
  have hC := pointCost_pos ha hm.1 hb'
  have hk := kernelBound_pos
  have hp := h.profile le_rfl (le_refl (1/100))
  have hi := hp.term_integrable phase_kernel
  have hj := (baseline_integrable f t).mono_set (Ioi_subset_Ioi hv'.le)
  have he := (Integrable.sub hi hj).abs.aemeasurable
  have hu := (integrate_bound hv' h.start.2 (show 0 ≤ 2*kernelBound/a*t^2 by positivity)
    hC.le hC.le le_rfl he
      (fun x hx => ⟨abs_nonneg _,h.reference_term hf ha ha' hb hv hm h₀ hx⟩)).2
  have hs : 1 ≤ scaleLog t := le_add_of_nonneg_right
    (log_nonneg ((one_le_div ht).mpr (htv.trans h.start.2)))
  have hs' : 1-log v ≤ scaleLog t := by
    unfold scaleLog
    rw [one_div,log_inv]
    linarith only [log_le_log ht htv]
  have hw : |power v phaseMean (speed f t R) - ∫ x in Ioi v, baseline f t x| ≤
      6*kernelBound/a * pointCost a m B * t^2 * scaleLog t := by
    unfold power
    rw [← integral_sub hi hj]
    apply (abs_integral_le_integral_abs.trans hu).trans
    have hh := add_le_add
      (mul_le_mul_of_nonneg_left hs' hC.le)
      (mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*pointCost a m B by positivity))
    have hg := mul_le_mul_of_nonneg_left hh (show 0 ≤ 2*kernelBound/a*t^2 by positivity)
    simp only [mul_div_assoc] at hg ⊢
    linarith only [hg]
  have hh := baseline_small ht hv' hv ha ha'
  apply (abs_sub_le _ (∫ x in Ioi v, baseline f t x) _).trans
  unfold firstCost
  rw [add_mul,add_mul]
  exact add_le_add hw (hh.trans (le_mul_of_one_le_right (by positivity) hs))

end HawkingRadiation.Density
