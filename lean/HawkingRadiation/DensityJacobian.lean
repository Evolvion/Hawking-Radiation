import HawkingRadiation.DensityOptical

/-! # Uniform smallness of the change of Jacobian

A pointwise common limit after the switch suffices. Monotonicity
upgrades the convergence on compact sets, and a single value in the
tail controls both profiles on the entire remaining half-line.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

private theorem compact_limit {X Y : ℕ → ℝ → ℝ} {Z : ℝ → ℝ}
    (hX : ∀ᶠ n in atTop, AntitoneOn (X n) (Ici 1))
    (hY : ∀ᶠ n in atTop, AntitoneOn (Y n) (Ici 1))
    (xlim : ∀ s ≥ 1, Tendsto (fun n => X n s) atTop (𝓝 (Z s)))
    (ylim : ∀ s ≥ 1, Tendsto (fun n => Y n s) atTop (𝓝 (Z s)))
    (hc : ContinuousOn Z (Ici 1)) (b : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc (1:ℝ) b, X n s - Y n s ≤ ε := by
  apply isCompact_Icc.induction_on (p := fun S =>
    ∀ᶠ n in atTop, ∀ s ∈ S, X n s - Y n s ≤ ε)
  · simp
  · intro S T h h'
    filter_upwards [h'] with n hn s hs
    exact hn s (h hs)
  · intro S T h h'
    filter_upwards [h,h'] with n hn hn' s hs
    exact hs.elim (hn s) (hn' s)
  intro x hx
  obtain ⟨d,hd,hδ⟩ := Metric.continuousWithinAt_iff.mp
    (hc x hx.1) (ε/4) (by positivity)
  let a := max 1 (x-d/2)
  let c := x+d/2
  have ha : 1 ≤ a := le_max_left _ _
  have hx' := hx.1
  have hb : 1 ≤ c := by unfold c; linarith
  have hh : dist a x < d := by
    rw [Real.dist_eq,abs_lt]
    unfold a
    constructor
    · linarith [le_max_right (1:ℝ) (x-d/2)]
    · rw [sub_lt_iff_lt_add,max_lt_iff]
      constructor <;> linarith
  have hh' : dist c x < d := by
    rw [Real.dist_eq,abs_lt]
    unfold c
    constructor <;> linarith
  have hl := hδ ha hh
  have hr := hδ hb hh'
  rw [Real.dist_eq,abs_lt] at hl hr
  have hlim := (xlim a ha).sub (ylim c hb)
  refine ⟨Icc a c, ?_, ?_⟩
  · rw [Metric.mem_nhdsWithin_iff]
    refine ⟨d/2, by positivity, ?_⟩
    intro s hs
    have hg := hs.1
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hg
    exact ⟨max_le hs.2.1 (by linarith),by unfold c; linarith⟩
  filter_upwards [hX,hY,hlim.eventually_lt_const
    (show Z a - Z c < ε by linarith)] with n hn hn' hv s hs
  have hs' := ha.trans hs.1
  exact (sub_le_sub (hn ha hs' hs.1) (hn' hs' hb hs.2)).trans hv.le

private theorem ordered_limit {X Y : ℕ → ℝ → ℝ} {Z : ℝ → ℝ}
    (hX : ∀ᶠ n in atTop, AntitoneOn (X n) (Ici 1))
    (hY : ∀ᶠ n in atTop, AntitoneOn (Y n) (Ici 1))
    (hY₀ : ∀ᶠ n in atTop, ∀ s ≥ 1, 0 ≤ Y n s)
    (xlim : ∀ s ≥ 1, Tendsto (fun n => X n s) atTop (𝓝 (Z s)))
    (ylim : ∀ s ≥ 1, Tendsto (fun n => Y n s) atTop (𝓝 (Z s)))
    (hc : ContinuousOn Z (Ici 1)) (hz : Tendsto Z atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≥ 1, X n s - Y n s ≤ ε := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_ge_atTop (1:ℝ)).and (hz.eventually_lt_const he)).exists
  filter_upwards [compact_limit hX hY xlim ylim hc b he,hX,hY₀,
    (xlim b hb).eventually_lt_const hb'] with n hn hx hy hv s hs
  rcases le_total s b with h|h
  · exact hn s ⟨hs,h⟩
  exact (sub_le_self _ (hy _ hs)).trans ((hx hb hs h).trans hv.le)

variable {e f : ℕ → Exterior} {t u v : ℕ → ℝ} {r R : ℕ → ℝ → ℝ}

private theorem profile (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n)) :
    (∀ᶠ n in atTop, AntitoneOn (fun s => (r n s-1)/t n) (Ici 1)) ∧
    (∀ᶠ n in atTop, ∀ s ≥ 1, 0 ≤ (r n s-1)/t n) := by
  constructor
  · filter_upwards [h] with n hn x hx y hy hxy
    exact div_le_div_of_nonneg_right
      (sub_le_sub_right (hn.anti (hn.start.2.trans hx) (hn.start.2.trans hy) hxy) _) hn.pos.le
  filter_upwards [h] with n hn s hs
  exact div_nonneg (sub_nonneg.mpr (hn.region s (hn.start.2.trans hs)).1.le) hn.pos.le

private theorem reciprocal {x y : ℝ} (hx : 1 < x) (hy : 1 < y) :
    |1/x^2 - 1/y^2| ≤ 2*|x-y| := by
  have hp := zero_lt_one.trans hx
  have hq := zero_lt_one.trans hy
  rw [show 1/x^2 - 1/y^2 = (y-x)*(x+y)/(x^2*y^2) by field_simp; ring,
    abs_div,abs_mul,abs_of_pos (add_pos hp hq),abs_of_pos (by positivity : 0 < x^2*y^2),
    abs_sub_comm y x,div_le_iff₀ (by positivity)]
  have hs : x+y ≤ 2*(x^2*y^2) := by
    have hh := one_le_pow₀ (n := 2) hx.le
    have hh' := one_le_pow₀ (n := 2) hy.le
    nlinarith
  linarith only [mul_le_mul_of_nonneg_left hs (abs_nonneg (x-y))]

theorem jac_limit {Z : ℝ → ℝ}
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (f n) (t n) (v n) (R n))
    (hr : ∀ s ≥ 1, Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s)))
    (hR : ∀ s ≥ 1, Tendsto (fun n => (R n s-1)/t n) atTop (𝓝 (Z s)))
    (hc : ContinuousOn Z (Ici 1)) (hz : Tendsto Z atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ≥ 1, |jac (r n) s - jac (R n) s| ≤ ε*t n := by
  obtain ⟨hx,hx₀⟩ := profile h
  obtain ⟨hy,hy₀⟩ := profile g
  have he' : 0 < ε/2 := by positivity
  filter_upwards [h,g,ordered_limit hx hy hy₀ hr hR hc hz he',
    ordered_limit hy hx hx₀ hR hr hc hz he'] with n hn gn hl hu s hs
  have ht := hn.pos
  unfold jac
  split
  · rw [sub_self,abs_zero]; positivity
  have h₁ := hl s hs
  have h₂ := hu s hs
  rw [← sub_div,sub_sub_sub_cancel_right,div_le_iff₀ ht] at h₁ h₂
  apply (reciprocal (hn.region s (hn.start.2.trans hs)).1
    (gn.region s (gn.start.2.trans hs)).1).trans
  rw [← le_div_iff₀' (by norm_num : (0:ℝ) < 2),abs_le]
  constructor <;> linarith

end HawkingRadiation.Density
