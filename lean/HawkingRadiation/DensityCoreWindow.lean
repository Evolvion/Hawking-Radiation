import HawkingRadiation.DensityCoreOuter

/-! # The finite inner comparison from optical data -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {e f : ℕ → Exterior} {t u v : ℕ → ℝ} {r R p q : ℕ → ℝ → ℝ}
  {P : ℝ → ℝ} {ρ B a m : ℝ}

private theorem first (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (g : ∀ᶠ n in atTop, Core (f n) (t n) (v n) (R n))
    (hf : ∀ᶠ n in atTop, RN (f n))
    (ha : 0 < a) (ha' : ∀ᶠ n in atTop, a ≤ alpha (f n))
    (hb : 1 ≤ B) (hq : Outer t v q P ρ B)
    (hm : m ∈ Ioc 0 (1/2)) (h₀ : ∀ᶠ n in atTop, m*v n ≤ y (f n) (101/100))
    {C : ℝ} (hC : firstCost a m B + (|radialLimit ρ P|+1) ≤ C) :
    ∀ᶠ n in atTop,
      |full ρ (t n) (q n) (f n) (v n) (R n) - leading (f n) (t n)| ≤
        C*(t n)^2 * scaleLog (t n) := by
  filter_upwards [g,hf,ha',h₀,hq.range hl hρ,(hq.radial_limit hl).abs.eventually_lt_const
    (by linarith : |radialLimit ρ P| < |radialLimit ρ P|+1)] with n gn hfn han hn hv hh
  have ht := gn.pos
  have hs : 1 ≤ scaleLog (t n) := le_add_of_nonneg_right
    (log_nonneg ((one_le_div ht).mpr (hv.1.trans gn.start.2)))
  rw [abs_div,abs_of_nonneg (sq_nonneg (t n)),div_lt_iff₀ (by positivity)] at hh
  have hu := gn.reference_first hfn ha han hb hv.2 hm hn hv.1
  unfold full
  rw [add_sub_right_comm]
  apply (abs_add_le _ _).trans
  apply (add_le_add hu (hh.le.trans (le_mul_of_one_le_right (by positivity) hs))).trans
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (sq_nonneg _))
    (zero_le_one.trans hs)

theorem core_window (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n))
    (hb : 1 ≤ B) (hp : Outer t u p P ρ B) (hq : Outer t v q P ρ B)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0)) :
    ∃ C, Window e t
      (fun n => full ρ (t n) (p n) (e n) (u n) (r n))
      (fun n => full ρ (t n) (q n) (reference (e n).τ) (v n) (R n))
      (fun n => max (u n) (v n))
      (fun n => speed (e n) (t n) (r n))
      (fun n => speed (reference (e n).τ) (t n) (R n)) ρ C := by
  let a := AStar/2
  let m := 1/(2*B)
  have ha : 0 < a := half_pos AStar_pos
  have ht := cold_scale hl.cold hl.scale
  have ha' : ∀ᶠ n in atTop, a ≤ alpha (reference (e n).τ) :=
    ((alpha_reference.comp ht).eventually_const_lt (half_lt_self AStar_pos)).mono fun _ hn => hn.le
  have hf := ht.eventually rn_reference
  have hb' := zero_lt_one.trans_le hb
  have hm : m ∈ Ioc 0 (1/2) := by
    unfold m
    exact ⟨by positivity,by field_simp; linarith⟩
  have h₀ : ∀ᶠ n in atTop, m*v n ≤ y (reference (e n).τ) (101/100) := by
    filter_upwards [g,hf,hq.range hl hρ] with n gn hfn hv
    apply le_trans _ (hfn.start gn.scale).1
    unfold m
    field_simp
    linarith [hv.2]
  let C := max (tailFactor a m) (firstCost a m B + (|radialLimit ρ P|+1))
  have hc : 0 ≤ C := (tailFactor_pos ha hm.1).le.trans (le_max_left _ _)
  have hr' : 1/100 ≤ ρ := by linarith
  refine ⟨C,hl.scale,hc,?_,?_,?_,?_,hr,
    first hl hρ g hf ha ha' hb hq hm h₀ (le_max_right _ _),
    radial_common hp hq hl hρ h g⟩
  · filter_upwards [h,g,hp.range hl hρ] with n hn gn hu
    exact ⟨hu.1.trans (le_max_left _ _), max_le hn.start.2 gn.start.2⟩
  · exact h.mono fun _ hn => hn.profile (le_max_left _ _) hr'
  · exact g.mono fun _ gn => gn.profile (le_max_right _ _) hr'
  filter_upwards [g,hf,h₀,ha'] with n gn hfn hn han
  exact gn.tails hfn hm hn (le_max_right _ _) ha han (le_max_left _ _)

/-- Both exchanges of integration and both endpoint shifts are now
resolved. The remaining inputs are geometric optical limits. -/
theorem inner_comparison (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n))
    (hb : 1 ≤ B) (hp : Outer t u p P ρ B) (hq : Outer t v q P ρ B)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0))
    (hm : Matching e (fun n => reference (e n).τ) t u v)
    (hz : ∀ s ≥ 1, Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s))) :
    InnerComparison e t ρ
      (fun n => full ρ (t n) (p n) (e n) (u n) (r n))
      (fun n => full ρ (t n) (q n) (reference (e n).τ) (v n) (R n)) := by
  obtain ⟨C,hC⟩ := core_window hl hρ h g hb hp hq hr
  have hw : Physical e t u v r R := by
    refine ⟨h,g,⟨B,hb,?_,(hq.range hl hρ).mono fun _ hn => hn.2⟩,hm,hz⟩
    filter_upwards [hp.range hl hρ,h] with n hn hn'
    exact hn.1.trans (le_mul_of_one_le_left hn'.start.1.le hb)
  exact hC.compare (by linarith) (hw.weighted hl hρ)

end HawkingRadiation.Density
