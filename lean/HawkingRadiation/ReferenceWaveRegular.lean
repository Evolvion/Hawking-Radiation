import HawkingRadiation.ReferenceWaveDilate

/-! # Finite part of an integral with a moving lower endpoint

The regularized constant includes a subtracted interval below the
cut, a boundary layer on the scale of the cut and an ordinary first
variation on the open half-line.
-/
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

theorem initial_limit {v : ℕ → ℝ → ℝ} {a t : ℕ → ℝ} {l M V : ℝ}
    (ha : Tendsto (fun n => a n/t n) atTop (𝓝 l))
    (hl : 0 < l) (hm : 0 ≤ M)
    (h : ∀ᶠ n in atTop, 0 < t n ∧ ContinuousOn (v n) (Ioi 0) ∧ ∀ x, 0 < x → |v n x| ≤ M)
    (hv : ∀ y, 0 < y → Tendsto (fun n => v n (t n*y)) atTop (𝓝 V)) :
    Tendsto (fun n => (∫ x in (0:ℝ)..a n, v n x)/t n) atTop (𝓝 (V*l)) := by
  let J := Ioc (0:ℝ) (l+1)
  let Y (n : ℕ) := Ioc (0:ℝ) (a n/t n)
  have he : ∀ᶠ n in atTop, 0 < a n/t n ∧ Y n ⊆ J := by
    filter_upwards [ha.eventually_const_lt hl,ha.eventually_lt_const
      (show l < l+1 by linarith)] with n hu hv'
    exact ⟨hu,Ioc_subset_Ioc_right hv'.le⟩
  have hh : Tendsto (fun n => ∫ y in J, (Y n).indicator (fun z => v n (t n*z)) y) atTop
      (𝓝 (∫ y in J, (Ioc (0:ℝ) l).indicator (fun _ => V) y)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M) ?_ ?_
      (integrableOn_const (by unfold J; rw [Real.volume_Ioc]; finiteness)) ?_
    · filter_upwards [h] with n hn
      have hc : ContinuousOn (fun y => v n (t n*y)) J :=
        hn.2.1.comp (by fun_prop) (fun _ hx => mul_pos hn.1 hx.1)
      exact (hc.aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioc
    · filter_upwards [h] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      rw [Real.norm_eq_abs]
      by_cases hp : y ∈ Y n
      · rw [indicator_of_mem hp]
        exact hn.2.2 _ (mul_pos hn.1 hy.1)
      rwa [indicator_of_notMem hp,abs_zero]
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae (ae_distinct l)] with y hy hy'
    rcases lt_or_gt_of_ne hy' with hy₁|hy₂
    · rw [indicator_of_mem (show y ∈ Ioc (0:ℝ) l from ⟨hy.1,hy₁.le⟩)]
      apply (hv _ hy.1).congr'
      filter_upwards [ha.eventually_const_lt hy₁] with n hn
      rw [indicator_of_mem (show y ∈ Y n from ⟨hy.1,hn.le⟩)]
    rw [indicator_of_notMem (show y ∉ Ioc (0:ℝ) l from fun h' => hy₂.not_ge h'.2)]
    apply tendsto_const_nhds.congr'
    filter_upwards [ha.eventually_lt_const hy₂] with n hn
    rw [indicator_of_notMem (show y ∉ Y n from fun h' => hn.not_ge h'.2)]
  have hs : Ioc (0:ℝ) l ⊆ J := Ioc_subset_Ioc_right (by linarith)
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hs,
    setIntegral_const,Real.volume_real_Ioc,sub_zero,max_eq_left hl.le,smul_eq_mul,mul_comm l] at hh
  apply hh.congr'
  filter_upwards [h,he] with n hn hu
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hu.2,
    show Y n = Ioc (0:ℝ) (a n/t n) from rfl,← intervalIntegral.integral_of_le hu.1.le,
    intervalIntegral.integral_comp_mul_left _ hn.1.ne',mul_zero,mul_div_cancel₀ _ hn.1.ne',
    smul_eq_mul,div_eq_inv_mul]

def regular (f g : ℝ → ℝ) (l V c : ℝ) :=
  (∫ x in (0:ℝ)..1, f x - c/x) + (∫ y in Ioi l, g y - c/y) +
    (∫ x in Ioi (1:ℝ), f x) - V*l - c*log l

theorem tail_limit {u : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {L : ℝ}
    (h : ∀ᶠ n in atTop, IntegrableOn (u n) (Ioi 1) ∧ ∀ x, 1 < x → |u n x| ≤ L/x^2)
    (hf : ∀ x, 1 < x → Tendsto (fun n => u n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in Ioi (1:ℝ), u n x) atTop (𝓝 (∫ x in Ioi (1:ℝ), f x)) := by
  have hi := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1)
    (by norm_num : (0:ℝ) < 1)).const_mul L
  refine tendsto_integral_filter_of_dominated_convergence _
    (h.mono fun _ hn => hn.1.aestronglyMeasurable) ?_ hi ?_
  · filter_upwards [h] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, Real.rpow_neg (zero_le_one.trans (le_of_lt hx)),Real.rpow_two,
      ← div_eq_mul_inv]
    exact hn.2 _ hx
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using hf x hx

theorem regular_limit {u v : ℕ → ℝ → ℝ} {a t c : ℕ → ℝ} {l V C M K L J : ℝ}
    {f g : ℝ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto (fun n => a n/t n) atTop (𝓝 l))
    (hc : Tendsto c atTop (𝓝 C))
    (hl : 1/2 ≤ l) (hm : 0 ≤ M) (hk : 0 ≤ K) (hj : 0 ≤ J)
    (h : ∀ᶠ n in atTop, 0 < t n ∧ t n/2 ≤ a n ∧ a n ≤ 1 ∧
      ContinuousOn (u n) (Icc (a n) 1) ∧ IntegrableOn (u n) (Ioi (a n)) ∧
      ContinuousOn (v n) (Ioi 0) ∧ IntegrableOn (v n) (Ioi 0) ∧
      (∀ x, 0 < x → |v n x| ≤ J) ∧
      (∀ x ∈ Ioc (a n) 1, |u n x-v n x-c n*(t n/x)| ≤ K*(t n/x)*√(t n/x) + M*t n) ∧
      (∀ x, 1 < x → |u n x-v n x| ≤ L*t n/x^2))
    (hv : ∀ y, 0 < y → Tendsto (fun n => v n (t n*y)) atTop (𝓝 V))
    (hf : ∀ x, 0 < x → Tendsto (fun n => (u n x-v n x)/t n) atTop (𝓝 (f x)))
    (hg : ∀ y, l < y → Tendsto (fun n => u n (t n*y)-v n (t n*y)) atTop (𝓝 (g y))) :
    Tendsto (fun n => ((∫ x in Ioi (a n), u n x) - (∫ x in Ioi (0:ℝ), v n x) -
      c n*t n*log (1/t n))/t n) atTop (𝓝 (regular f g l V C)) := by
  have h₀ : 0 < l := by linarith
  let F (n : ℕ) (x : ℝ) := u n x-v n x-c n*(t n/x)
  have hi := initial_limit ha h₀ hj (h.mono fun _ hn =>
    ⟨hn.1,hn.2.2.2.2.2.1,hn.2.2.2.2.2.2.2.1⟩) hv
  have hn : Tendsto (fun n => (∫ x in a n..1, F n x)/t n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, f x-C/x) + ∫ y in Ioi l, g y-C/y)) := by
    refine dilate ht ha hl hm hk ?_ ?_ ?_
    · filter_upwards [h] with n hn
      obtain ⟨hp,hu,hw,hc',_,hd,_,_,he,_⟩ := hn
      refine ⟨hp,hu,hw,?_,he⟩
      intro x hx
      have hx' := ((half_pos hp).trans_le hu).trans_le hx.1
      exact ((hc' _ hx).sub (hd.continuousWithinAt (show x ∈ Ioi (0:ℝ) from hx') |>.mono
        (fun _ hz => ((half_pos hp).trans_le hu).trans_le hz.1))).sub
        (continuousWithinAt_const.mul (continuousWithinAt_const.div continuousWithinAt_id hx'.ne'))
    · intro x hx
      apply ((hf x hx.1).sub (hc.div_const x)).congr'
      filter_upwards [h] with n hn'
      have hp := hn'.1
      unfold F
      field_simp
    intro y hy
    apply ((hg y hy).sub (hc.div_const y)).congr'
    filter_upwards [h] with n hn'
    have hp := hn'.1
    unfold F
    field_simp
  have ht' : Tendsto (fun n => ∫ x in Ioi (1:ℝ), (u n x-v n x)/t n) atTop
      (𝓝 (∫ x in Ioi (1:ℝ), f x)) := by
    refine tail_limit (L := L) ?_ (fun _ hx => hf _ (zero_lt_one.trans hx))
    filter_upwards [h] with n hn'
    obtain ⟨hp,_,hw,_,hu,_,hv',_,_,he⟩ := hn'
    refine ⟨((hu.mono_set (Ioi_subset_Ioi hw)).sub
      (hv'.mono_set (Ioi_subset_Ioi zero_le_one))).div_const _,?_⟩
    intro x hx
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (he _ hx).trans_eq (by ring)
  apply (((hn.add ht').sub hi).sub (hc.mul (ha.log h₀.ne'))).congr'
  filter_upwards [h] with n hn'
  obtain ⟨hp,hu,hw,_,hi',_,hj',_⟩ := hn'
  have ha' := (half_pos hp).trans_le hu
  have hz : 0 ∉ uIcc (a n) 1 := by rw [uIcc_of_le hw]; exact fun hx => ha'.not_ge hx.1
  have hd : IntervalIntegrable (fun x => c n*(t n/x)) volume (a n) 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc hw
    intro x hx
    have hx' := ha'.trans_le hx.1
    fun_prop (disch := positivity)
  have he : (∫ x in a n..1, c n*(t n/x)) = c n*t n*log (1/a n) := by
    rw [← integral_inv hz,← intervalIntegral.integral_const_mul]
    simp only [div_eq_mul_inv,mul_assoc]
  have hi₀ : IntegrableOn (fun x => u n x-v n x) (Ioi (a n)) :=
    hi'.sub (hj'.mono_set (Ioi_subset_Ioi ha'.le))
  have hi₁ := (intervalIntegrable_iff_integrableOn_Ioc_of_le hw).mpr
    (hi₀.mono_set Ioc_subset_Ioi_self)
  unfold F
  rw [intervalIntegral.integral_sub hi₁ hd,he,← intervalIntegral.integral_Ioi_sub_Ioi hi₀ hw,
    ← intervalIntegral.integral_Ioi_sub_Ioi hj' ha'.le,
    integral_sub hi' (hj'.mono_set (Ioi_subset_Ioi ha'.le)),integral_div,
    log_div one_ne_zero hp.ne',log_div ha'.ne' hp.ne',log_div one_ne_zero ha'.ne']
  field_simp
  ring

end HawkingRadiation.ReferenceWave
