import HawkingRadiation.ReferenceWaveSlide

/-! # The finite limit of a two-scale integral -/
open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

theorem dilate {F : ℕ → ℝ → ℝ} {f g : ℝ → ℝ} {a t : ℕ → ℝ} {l M K : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto (fun n => a n/t n) atTop (𝓝 l))
    (hl : 1/2 ≤ l) (hm : 0 ≤ M) (hk : 0 ≤ K)
    (h : ∀ᶠ n in atTop, 0 < t n ∧ t n/2 ≤ a n ∧ a n ≤ 1 ∧
      ContinuousOn (F n) (Icc (a n) 1) ∧ ∀ x ∈ Ioc (a n) 1,
        |F n x| ≤ K*(t n/x)*√(t n/x) + M*t n)
    (hf : ∀ x ∈ Ioc (0:ℝ) 1, Tendsto (fun n => F n x/t n) atTop (𝓝 (f x)))
    (hg : ∀ y, l < y → Tendsto (fun n => F n (t n*y)) atTop (𝓝 (g y))) :
    Tendsto (fun n => (∫ x in a n..1, F n x)/t n) atTop
      (𝓝 ((∫ x in (0:ℝ)..1, f x) + ∫ y in Ioi l, g y)) := by
  let G (n : ℕ) (x : ℝ) := clip (M*t n) (F n x)
  let H (n : ℕ) (x : ℝ) := F n x-G n x
  have ha' : Tendsto a atTop (𝓝 0) := by
    have hu := ha.mul ht
    rw [mul_zero] at hu
    exact hu.congr' (h.mono fun _ hn => div_mul_cancel₀ _ hn.1.ne')
  have h₀ : ∀ᶠ n in atTop, 0 < t n ∧ t n/2 ≤ a n ∧ a n ≤ 1 ∧
      ContinuousOn (G n) (Icc (a n) 1) ∧ ContinuousOn (H n) (Icc (a n) 1) ∧
      ∀ x ∈ Ioc (a n) 1, |G n x| ≤ M*t n ∧
        |H n x| ≤ K*(t n/x)*√(t n/x) := by
    filter_upwards [h] with n hn
    obtain ⟨hp,hu,hv,hc,he⟩ := hn
    have hi : ContinuousOn (G n) (Icc (a n) 1) :=
      (continuous_clip _).comp_continuousOn hc
    refine ⟨hp,hu,hv,hi,hc.sub hi,?_⟩
    intro x hx
    have hx' := ((half_pos hp).trans_le hu).trans hx.1
    exact clipped (by positivity) (by positivity) (he x hx)
  have h₁ : Tendsto (fun n => ∫ x in a n..1, G n x/t n) atTop
      (𝓝 (∫ x in (0:ℝ)..1, f x)) := by
    refine move_left zero_le_one hm ha' ?_ ?_
    · filter_upwards [h₀] with n hn
      obtain ⟨hp,hu,hv,hc,_,he⟩ := hn
      refine ⟨(half_pos hp).le.trans hu,hv,hc.div_const _,?_⟩
      intro x hx
      rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
      exact (he _ hx).1
    intro x hx
    have hp := hx.1
    have hh := (ht.div_const x).sqrt.const_mul (K/x)
    rw [zero_div,sqrt_zero,mul_zero] at hh
    have hz : Tendsto (fun n => H n x/t n) atTop (𝓝 0) := by
      refine vanish hh ?_
      filter_upwards [h₀,ha'.eventually_lt_const hp] with n hn he
      have hu := hn.1
      rw [abs_div,abs_of_pos hu,div_le_iff₀ hu]
      exact (hn.2.2.2.2.2 _ ⟨he,hx.2⟩).2.trans_eq (by ring)
    have hu := (hf _ hx).sub hz
    rw [sub_zero] at hu
    exact hu.congr' (.of_forall fun _ => by unfold H; ring)
  have hc : IntegrableOn (fun y : ℝ => K*y^(-(1+1/2):ℝ)) (Ioi (1/2)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
  have h₂ : Tendsto (fun n => ∫ y in (a n/t n)..(1/t n), H n (t n*y)) atTop
      (𝓝 (∫ y in Ioi l, g y)) := by
    refine slide measurableSet_Ioi hc measurableSet_Ioi (Ioi_subset_Ioi hl) ?_ ?_ ?_ ?_
    · filter_upwards [h₀] with n hn
      obtain ⟨hp,hu,hv,_,hi,he⟩ := hn
      have hz : 1/2 ≤ a n/t n := (le_div_iff₀ hp).mpr (by linarith)
      have hd (x : ℝ) (hx : x ∈ Icc (a n/t n) (1/t n)) : t n*x ∈ Icc (a n) 1 :=
        ⟨(div_le_iff₀' hp).mp hx.1,(le_div_iff₀' hp).mp hx.2⟩
      refine ⟨div_le_div_of_nonneg_right hv hp.le,Ioc_subset_Ioi_self.trans
          (Ioi_subset_Ioi hz),hi.comp (by fun_prop) (fun _ hx => hd _ hx),?_⟩
      intro x hx
      have hx' := (by norm_num : (0:ℝ) < 1/2).trans (hz.trans_lt hx.1)
      have hy : t n*x ∈ Ioc (a n) 1 :=
        ⟨(div_lt_iff₀' hp).mp hx.1,(le_div_iff₀' hp).mp hx.2⟩
      apply (he _ hy).2.trans_eq
      rw [show t n/(t n*x) = x⁻¹ by field_simp,Real.rpow_neg hx'.le,
        Real.rpow_add hx',Real.rpow_one,← Real.sqrt_eq_rpow,Real.sqrt_inv]
      simp [mul_comm,mul_assoc]
    · intro x hx
      have hx' : 0 < x := lt_trans (by norm_num : (0:ℝ) < 1/2) hx
      positivity
    · filter_upwards [ae_restrict_of_ae (ae_distinct l)] with x hx
      rcases lt_or_gt_of_ne hx with hlo|hhi
      · filter_upwards [ha.eventually_const_lt hlo] with n hn
        exact iff_of_false (fun hu => hn.not_ge hu.1.le) (not_lt_of_ge hlo.le)
      have hu := ht.mul_const x
      rw [zero_mul] at hu
      filter_upwards [ha.eventually_lt_const hhi,hu.eventually_lt_const zero_lt_one,h₀]
        with n hn hm' hv
      exact iff_of_true ⟨hn,(le_div_iff₀' hv.1).mpr hm'.le⟩ hhi
    intro y hy
    have hy' : l < y := hy
    have hu := ht.mul_const y
    rw [zero_mul] at hu
    have he := ht.const_mul M
    rw [mul_zero] at he
    have hz : Tendsto (fun n => G n (t n*y)) atTop (𝓝 0) := by
      refine vanish he ?_
      filter_upwards [ha.eventually_lt_const hy',hu.eventually_lt_const zero_lt_one,h₀]
        with n hn hm' hv
      exact (hv.2.2.2.2.2 _ ⟨(div_lt_iff₀' hv.1).mp hn,hm'.le⟩).1
    simpa only [sub_zero] using (hg y hy').sub hz
  apply (h₁.add h₂).congr'
  filter_upwards [h₀] with n hn
  obtain ⟨hp,_,hv,hc',hi,_⟩ := hn
  rw [intervalIntegral.integral_div,intervalIntegral.integral_comp_mul_left _ hp.ne',
    mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne',smul_eq_mul,← div_eq_inv_mul,
    ← add_div,← intervalIntegral.integral_add (hc'.intervalIntegrable_of_Icc hv)
      (hi.intervalIntegrable_of_Icc hv)]
  simp only [H,add_sub_cancel]

end HawkingRadiation.ReferenceWave
