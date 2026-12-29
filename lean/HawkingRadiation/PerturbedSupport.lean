import HawkingRadiation.PerturbedSupportPath

/-! # Two-sided mass–lapse comparison up to the endpoints of the calibration interval -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Exterior

open Support

variable (e : Exterior) {l δ r a b w B : ℝ}

theorem perturbed_trial (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000)
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r))
    (hm : ∀ v ∈ Icc 0 (e.Z r), e.perturbed l δ r v ≤ e.perturbed l δ r w)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, ∃ v ∈ Icc 0 (e.Z s),
      e.perturbed l δ r w + ε * r < e.perturbed l δ s v + ε * s := by
  have hg := e.perturbedDrift_nonneg hl hd hr hw
  have h₀ : ∃ d, HasDerivAt (fun s => e.perturbed l δ s w) d r ∧ 0 ≤ d :=
    ⟨_,e.perturbed_path hl hr hw (hasDerivAt_const r w),by simpa using hg⟩
  rcases hw.1.eq_or_lt with h | h
  · obtain ⟨_,hder,hpos⟩ := h₀
    filter_upwards [Envelope.tilted_growth hder hpos he] with s hs
    exact ⟨_,⟨hw.1,h ▸ e.Z_nonneg s⟩,hs⟩
  have hpart := Envelope.partial_nonneg h hw.2 hm (e.perturbed_partial hl hr hw)
  refine Envelope.trial he h (hw.2.trans (min_le_left _ _)) (e.W_of_pos hw h)
    (e.dcap hr).continuousAt (e.dW hr).continuousAt h₀ ?_ ?_
  · rintro rfl
    refine ⟨_,e.perturbed_path hl hr hw (e.dcap hr),add_nonneg hg (mul_nonneg hpart ?_)⟩
    exact div_nonneg (mul_nonneg (e.u_bounds hr.le).1 (e.mass_gain hr hw)) (sqrt_nonneg _)
  · rintro rfl
    have hu := e.U_nonneg hr
    have hv := e.V_nonneg hr.le
    have hr₀ : 0 < r := by linarith
    have hs := adjusted_support hl hd (e.c_mem hr.le hw) (e.x_lower hr.le hw)
    exact ⟨_,e.perturbed_pressure hl hr hw,by positivity⟩

theorem perturbed_continuous (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (ha : 1 ≤ a) (b : ℝ) :
    ContinuousOn (fun z : ℝ × ℝ => e.perturbed l δ z.1 (z.2 * e.Z z.1)) (Icc a b ×ˢ Icc 0 1) := by
  rw [e.perturbed_form]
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
  have hK := (dAdjustedK (δ:=δ) hl (e.c_mem hr hw)).continuousAt
  have hc' : ContinuousWithinAt (fun y : ℝ × ℝ => e.c y.1 (y.2 * e.Z y.1))
      (Icc a b ×ˢ Icc 0 1) z := hc
  exact ((hL.log (e.L_pos hr hw.1).ne').add
    (continuousWithinAt_const.mul (hA.log (e.A_pos hr).ne'))).sub
      (ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ × ℝ => e.c y.1 (y.2 * e.Z y.1)) hK hc')

theorem perturbed_compare (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000)
    (ha : 1 < a) (hab : a ≤ b) (hw : w ∈ Icc 0 (e.Z a))
    (hb : ∀ v ∈ Icc 0 (e.Z b), e.perturbed l δ b v ≤ B) :
    e.perturbed l δ a w ≤ B :=
  Envelope.compare hab (fun r _ => e.Z_nonneg r) (e.perturbed_continuous hl ha.le b)
    (fun _ hr _ hv => e.perturbed_trial hl hd (ha.trans_le hr.1) hv) hw hb

theorem perturbed_decreasing (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hd : |δ| ≤ 1/10000) (hr : 60 ≤ r) (hM : e.Mg r ≤ 3) : StrictAntiOn (e.perturbed l δ r) (Icc 0 (e.Z r)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (e.Z r))
  · exact fun _ hw => (e.perturbed_partial (δ:=δ) hl hr1 hw).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro w hw
  have hv : w ∈ Icc 0 (e.Z r) := Ioo_subset_Icc_self hw
  rw [(e.perturbed_partial (δ:=δ) hl hr1 hv).deriv, perturbedMarginal]
  have hc := e.c_mem hr1.le hv
  have hL := e.L_pos hr1.le hv.1
  have hM' := (e.mass_ge_one hr1.le).trans (e.M_le_Mg hr1.le)
  have hq : e.Mg r ^ 2 / r ≤ 1 := (div_le_one hr0).mpr (by nlinarith)
  have hx : 15 ≤ e.x r w :=
    (le_div_iff₀ hL).mpr (by linarith [e.L_upper hr1.le hv])
  have hk := adjustedSlope_lower hl hd hc
  apply div_neg_of_neg_of_pos _ (mul_pos hr0 hL)
  nlinarith [hc.2, hk]

theorem perturbed_bound (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hd : |δ| ≤ 1/10000)
    (ha : 1 < a) (hab : a ≤ b) (hw : w ∈ Icc 0 (e.Z a)) (hb : 60 ≤ b) (hm : e.Mg b ≤ 3) :
    e.perturbed l δ a w ≤ log (e.Mg b) := by
  apply e.perturbed_compare hl hd ha hab hw
  intro v hv
  have hz : (0 : ℝ) ∈ Icc 0 (e.Z b) := ⟨le_rfl, e.Z_nonneg b⟩
  have hb' := ha.le.trans hab
  refine ((e.perturbed_decreasing hl hd hb hm).antitoneOn hz hv hv.1).trans ?_
  have h₀ := log_nonpos (e.A_pos hb').le (e.lapse_le_one hb')
  have h₁ := mul_nonpos_of_nonneg_of_nonpos (adjusted_pos hl hd).le h₀
  have h₂ := log_le_log (e.L_pos hb' hz.1) (show e.L b 0 ≤ e.Mg b by
    simpa [L] using e.M_le_Mg hb')
  rw [e.perturbed_form]
  simp only [adjustedK,c,zero_div,K_zero,G_zero,mul_zero,sub_zero]
  exact (add_le_of_nonpos_right h₁).trans h₂

end HawkingRadiation.Exterior
