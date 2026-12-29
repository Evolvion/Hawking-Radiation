import HawkingRadiation.Barrier

/-! # A strict form of the mass–lapse inequality

On an interval separated from the stationary pressure branch, subtract a
constant multiple of log A from the calibrated score. Positivity of the
support polynomial still gives a monotone envelope. In particular a small
change in the score bounds the whole lapse change across such an interval.
This argument works across arbitrary ties of the active constraints.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Exterior

open Support

variable (e : Exterior) {l r w δ a b B : ℝ}

def tilted (l δ r w : ℝ) := e.score l r w - δ * log (e.A r)

def Separated (l δ a b : ℝ) : Prop :=
  ∀ r ∈ Ico a b, ∀ w ∈ Icc 0 (e.Z r),
    (∀ v ∈ Icc 0 (e.Z r), e.score l r v ≤ e.score l r w) →
    δ ≤ (e.x r w - X l (e.c r w))^2/25

theorem dlogA (hr : 1 < r) : HasDerivAt (fun s => log (e.A s)) (e.U r / r) r := by
  have ha := e.A_pos hr.le
  apply ((e.dA hr).log ha.ne').congr_deriv
  unfold U
  field_simp

theorem strict_drift (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hd : δ ≤ l)
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r)) :
    δ * (e.U r/r) ≤ e.drift l r w := by
  have hU := e.U_nonneg hr
  have hr₀ : 0 < r := by linarith
  have hc := e.c_mem hr.le hw
  have hp := hc.1
  have hk : 0 < kappa l (e.c r w) := by linarith [(kappa_bounds hl hc).1]
  have hL := e.L_pos hr.le hw.1
  have hg := e.mass_gain hr hw
  unfold drift
  refine le_trans (mul_le_mul_of_nonneg_right hd (div_nonneg hU hr₀.le)) ?_
  rw [← mul_div_assoc]
  exact le_add_of_nonneg_left (by positivity)

theorem tilted_step (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hd : δ ≤ l)
    (hr : 1 < r) (hw : w ∈ Icc 0 (e.Z r))
    (hm : ∀ v ∈ Icc 0 (e.Z r), e.score l r v ≤ e.score l r w)
    (hx : δ ≤ (e.x r w - X l (e.c r w))^2/25)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, ∃ v ∈ Icc 0 (e.Z s),
      e.tilted l δ r w + ε * r < e.tilted l δ s v + ε * s := by
  have ha := (e.dlogA hr).const_mul δ
  have hg := e.strict_drift hl hd hr hw
  have h₀ : ∃ d, HasDerivAt (fun s => e.tilted l δ s w) d r ∧ 0 ≤ d :=
    ⟨_,(e.score_path hl hr hw (hasDerivAt_const r w)).fun_sub ha,
      sub_nonneg.mpr (by simpa using hg)⟩
  rcases hw.1.eq_or_lt with h | h
  · obtain ⟨_,hder,hpos⟩ := h₀
    filter_upwards [Envelope.tilted_growth hder hpos he] with s hs
    exact ⟨_,⟨hw.1,h ▸ e.Z_nonneg s⟩,hs⟩
  have hpart := Envelope.partial_nonneg h hw.2 hm (e.score_partial hl hr hw)
  refine Envelope.trial he h (hw.2.trans (min_le_left _ _)) (e.W_of_pos hw h)
    (e.dcap hr).continuousAt (e.dW hr).continuousAt h₀ ?_ ?_
  · rintro rfl
    refine ⟨_,(e.score_path hl hr hw (e.dcap hr)).fun_sub ha,
      sub_nonneg.mpr (hg.trans (le_add_of_nonneg_right (mul_nonneg hpart ?_)))⟩
    exact div_nonneg (mul_nonneg (e.u_bounds hr.le).1 (e.mass_gain hr hw)) (sqrt_nonneg _)
  · rintro rfl
    have hu := e.U_nonneg hr
    have hv := e.V_nonneg hr.le
    have hr₀ : 0 < r := by linarith
    have hs := hx.trans (supporting_gap hl (e.c_mem hr.le hw) (e.x_lower hr.le hw))
    refine ⟨_,(e.score_pressure hl hr hw).fun_sub ha,sub_nonneg.mpr ?_⟩
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hs hu) hr₀.le).trans
      (le_add_of_nonneg_right (by positivity))

theorem tilted_compare (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hd : δ ≤ l)
    (ha : 1 < a) (hab : a ≤ b) (hx : e.Separated l δ a b) (hw : w ∈ Icc 0 (e.Z a))
    (hb : ∀ v ∈ Icc 0 (e.Z b), e.tilted l δ b v ≤ B) :
    e.tilted l δ a w ≤ B := by
  have hA := e.cA.comp (continuousOn_fst (s := Icc a b ×ˢ Icc (0:ℝ) 1))
    (fun _ hz => ha.le.trans hz.1.1)
  have hc := (e.score_continuous hl ha.le b).sub
    ((continuousOn_const (c := δ)).mul (hA.log (fun _ hz => (e.A_pos (ha.le.trans hz.1.1)).ne')))
  refine Envelope.compare (F := e.tilted l δ) hab (fun r _ => e.Z_nonneg r) hc ?_ hw hb
  intro r hr v hv hm
  have h : ∀ u ∈ Icc 0 (e.Z r), e.score l r u ≤ e.score l r v :=
    fun u hu => (sub_le_sub_iff_right _).mp (hm u hu)
  exact e.tilted_step hl hd (ha.trans_le hr.1) hv h (hx r hr v hv h)

end HawkingRadiation.Exterior
