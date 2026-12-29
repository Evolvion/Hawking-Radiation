import HawkingRadiation.Calibration

/-! # The finite-radius mass–lapse inequality

A comparison of two arbitrary radii, with the charge maximised at
the outer radius. The right-end upper bound is sharpened to log Mg
when Mg is small compared with the outer radius.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Exterior

open Support

variable (e : Exterior) {l r w a b B : ℝ}

theorem tilted_trial (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r))
    (hm : ∀ v ∈ Icc 0 (e.Z r), e.score l r v ≤ e.score l r w)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, ∃ v ∈ Icc 0 (e.Z s),
      e.score l r w + ε * r < e.score l s v + ε * s := by
  have h₀ := e.fixed_branch hl hr hw
  rcases hw.1.eq_or_lt with h | h
  · obtain ⟨_, hd, hpos⟩ := h₀
    filter_upwards [Envelope.tilted_growth hd hpos he] with s hs
    exact ⟨w, ⟨hw.1, h ▸ e.Z_nonneg s⟩, hs⟩
  have hpart := Envelope.partial_nonneg h hw.2 hm (e.score_partial hl hr hw)
  refine Envelope.trial he h (hw.2.trans (min_le_left _ _)) (e.W_of_pos hw h)
    (e.dcap hr).continuousAt (e.dW hr).continuousAt h₀ ?_ ?_
  · rintro rfl
    exact e.cap_branch hl hr hw hpart
  · rintro rfl
    exact e.pressure_branch hl hr hw hpart

theorem score_continuous (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (ha : 1 ≤ a) (b : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => e.score l z.1 (z.2 * e.Z z.1)) (Icc a b ×ˢ Icc 0 1) := by
  intro z hz
  have hr := ha.trans hz.1.1
  have hr0 : 0 < z.1 := by linarith
  have hw : z.2 * e.Z z.1 ∈ Icc 0 (e.Z z.1) :=
    ⟨mul_nonneg hz.2.1 (e.Z_nonneg _), mul_le_of_le_one_left (e.Z_nonneg _) hz.2.2⟩
  have hm : MapsTo (@Prod.fst ℝ ℝ) (Icc a b ×ˢ Icc (0:ℝ) 1) (Ici 1) :=
    fun _ h => ha.trans h.1.1
  have hZ := (e.continuous_Z.comp continuousOn_fst hm) z hz
  have hA := (e.cA.comp continuousOn_fst hm) z hz
  have hM := ((continuousOn_id.mul (continuousOn_const.sub e.cf) :
    ContinuousOn e.M (Ici 1)).comp continuousOn_fst hm) z hz
  have hW := continuousWithinAt_snd.mul hZ
  have hL := hM.add (hW.div continuousWithinAt_fst hr0.ne')
  have hc := hW.div (hL.pow 2) (pow_ne_zero 2 (e.L_pos hr hw.1).ne')
  have hK := (hasDerivAt_K hl (e.c_mem hr hw)).continuousAt
  have hc' : ContinuousWithinAt (fun y : ℝ × ℝ => e.c y.1 (y.2 * e.Z y.1))
      (Icc a b ×ˢ Icc 0 1) z := hc
  exact ((hL.log (e.L_pos hr hw.1).ne').add
    (continuousWithinAt_const.mul (hA.log (e.A_pos hr).ne'))).sub
      (ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ × ℝ => e.c y.1 (y.2 * e.Z y.1)) hK hc')

/-- The tilted comparison proves the monotone envelope assertion without
any differentiability assumptions on a maximising selector. -/
theorem score_compare (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (ha : 1 < a) (hab : a ≤ b) (hw : w ∈ Icc 0 (e.Z a))
    (hb : ∀ v ∈ Icc 0 (e.Z b), e.score l b v ≤ B) :
    e.score l a w ≤ B :=
  Envelope.compare hab (fun r _ => e.Z_nonneg r) (e.score_continuous hl ha.le b)
    (fun _ hr _ hv => e.tilted_trial hl (ha.trans_le hr.1) hv) hw hb

theorem L_upper (hr : 1 ≤ r) (hw : w ∈ Icc 0 (e.Z r)) :
    e.L r w ≤ e.Mg r + e.Mg r ^ 2 / r :=
  add_le_add (e.M_le_Mg hr)
    (div_le_div_of_nonneg_right (hw.2.trans (e.Z_le_Mg_sq hr)) (by linarith))

theorem score_log_le (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 ≤ r) (hw : w ∈ Icc 0 (e.Z r)) :
    e.score l r w ≤ log (e.L r w) := by
  have hl₀ : 0 ≤ l := by linarith [hl.1]
  have hA := log_nonpos (e.A_pos hr).le (e.lapse_le_one hr)
  have hc := (e.c_mem hr hw).1
  have hK := (K_bounds hl hc).1
  unfold score
  linarith [mul_nonpos_of_nonneg_of_nonpos hl₀ hA, mul_nonneg hc (show (0:ℝ) ≤ 11/100 by norm_num)]

theorem finite_support (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (ha : 1 < a) (hab : a ≤ b) (hw : w ∈ Icc 0 (e.Z a)) :
    e.score l a w ≤ log (e.Mg b + e.Mg b ^ 2 / b) := by
  have hb := ha.le.trans hab
  exact e.score_compare hl ha hab hw fun _ hv =>
    (e.score_log_le hl hb hv).trans (log_le_log (e.L_pos hb hv.1) (e.L_upper hb hv))

/-- The active upper cap is the unique maximiser on [a,6]. -/
theorem score_increasing (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 1 < r) (hr' : r ≤ 6) : StrictMonoOn (e.score l r) (Icc 0 (e.Z r)) := by
  have hr0 : 0 < r := by linarith
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (e.Z r))
  · exact fun _ hw => (e.score_partial hl hr hw).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro w hw
  have hv : w ∈ Icc 0 (e.Z r) := Ioo_subset_Icc_self hw
  rw [(e.score_partial hl hr hv).deriv, marginal]
  have hc := e.c_mem hr.le hv
  have hL := e.L_pos hr.le hv.1
  have hL' := (e.mass_ge_one hr.le).trans (show e.M r ≤ e.L r w from
    le_add_of_nonneg_right (div_nonneg hv.1 hr0.le))
  have hx : e.x r w ≤ 6 :=
    (div_le_iff₀ hL).mpr (by linarith)
  have hk := kappa_bounds hl hc
  apply div_pos _ (mul_pos hr0 hL)
  nlinarith [hc.1, hk.1, hk.2]

/-- At sufficiently large radius no nonzero charge can maximise the score. -/
theorem score_decreasing (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hr : 60 ≤ r) (hM : e.Mg r ≤ 3) : StrictAntiOn (e.score l r) (Icc 0 (e.Z r)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (e.Z r))
  · exact fun _ hw => (e.score_partial hl hr1 hw).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro w hw
  have hv : w ∈ Icc 0 (e.Z r) := Ioo_subset_Icc_self hw
  rw [(e.score_partial hl hr1 hv).deriv, marginal]
  have hc := e.c_mem hr1.le hv
  have hL := e.L_pos hr1.le hv.1
  have hM' := (e.mass_ge_one hr1.le).trans (e.M_le_Mg hr1.le)
  have hq : e.Mg r ^ 2 / r ≤ 1 := (div_le_one hr0).mpr (by nlinarith)
  have hx : 15 ≤ e.x r w :=
    (le_div_iff₀ hL).mpr (by linarith [e.L_upper hr1.le hv])
  have hk := kappa_bounds hl hc
  apply div_neg_of_neg_of_pos _ (mul_pos hr0 hL)
  nlinarith [hc.2, hk.1]

theorem finite_support_sharp (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (ha : 1 < a) (hab : a ≤ b) (hw : w ∈ Icc 0 (e.Z a))
    (hb : 60 ≤ b) (hM : e.Mg b ≤ 3) :
    e.score l a w ≤ log (e.Mg b) := by
  apply e.score_compare hl ha hab hw
  intro v hv
  have hz : (0 : ℝ) ∈ Icc 0 (e.Z b) := ⟨le_rfl, e.Z_nonneg b⟩
  have hb' := ha.le.trans hab
  have h := (e.score_decreasing hl hb hM).antitoneOn hz hv hv.1
  refine h.trans ((e.score_log_le hl hb' hz).trans (log_le_log (e.L_pos hb' hz.1) ?_))
  simpa [L] using e.M_le_Mg hb'

end HawkingRadiation.Exterior
