import HawkingRadiation.DensityOptical

/-! # The common optical limit forces every moving lapse limit

A deficient lapse at the radius 1 + εt would bound the inward speed
on the entire remaining tail strictly below the speed of the limiting
profile. A single fixed difference quotient detects this gap.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

/-- The limiting radius after the switch, in units of t. -/
def Z (s : ℝ) := 4*π/(AStar*(exp (4*π*s)-1))

theorem Z_cont : ContinuousOn Z (Ici 1) := by
  intro s hs
  have hh := zero_lt_one.trans_le (show 1 ≤ s from hs)
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*s by positivity))
  have ha := AStar_pos
  unfold Z
  fun_prop (disch := positivity)

theorem Z_limit : Tendsto Z atTop (𝓝 0) := by
  have hg : Tendsto (fun s : ℝ => exp (4*π*s)-1) atTop atTop := by
    refine tendsto_atTop_mono ?_ (tendsto_id.const_mul_atTop (show 0 < 4*π by positivity))
    intro x
    simp only [id_eq]
    linarith only [add_one_le_exp (4*π*x)]
  have ht := (hg.const_mul_atTop AStar_pos).inv_tendsto_atTop.const_mul (4*π)
  unfold Z
  simpa [div_eq_mul_inv] using ht

theorem Z_pos {s : ℝ} (hs : 0 < s) : 0 < Z s := by
  have ha := AStar_pos
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*s by positivity))
  unfold Z; positivity

theorem dZ {s : ℝ} (hs : 0 < s) :
    HasDerivAt Z (-(4*π*Z s + AStar*(Z s)^2)) s := by
  have ha := AStar_pos
  have hx := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*s by positivity))
  apply ((hasDerivAt_const s (4*π)).fun_div (((((hasDerivAt_id' s).const_mul
    (4*π)).exp).sub_const 1).const_mul AStar) (by positivity)).congr_deriv
  unfold Z
  field_simp
  ring

private theorem slope_gap {a s : ℝ} (ha : a < AStar) (hs : 0 < s) :
    ∃ b > s, 4*π*Z s + a*(Z s)^2 < (Z s-Z b)/(b-s) := by
  have hz := Z_pos hs
  have hh : -(4*π*Z s + AStar*(Z s)^2) < -(4*π*Z s+a*(Z s)^2) := by
    linarith only [mul_lt_mul_of_pos_right ha (sq_pos_of_pos hz)]
  have hg := ((dZ hs).tendsto_slope.mono_left (nhdsGT_le_nhdsNE s)).eventually_lt_const hh
  have hw : ∀ᶠ x in 𝓝[>] s, s < x := self_mem_nhdsWithin
  obtain ⟨b,hb,hb'⟩ := (hw.and hg).exists
  rw [slope_def_field] at hb'
  exact ⟨b,hb,by rw [← neg_sub,neg_div]; linarith only [hb']⟩

private def limitSpeed (t a z : ℝ) :=
  4*π*z + a*z^2 + 4*t*z^2*(4*π+7*z)

variable {e : Exterior} {t u s b a ε : ℝ} {r : ℝ → ℝ}

private theorem speed_upper (h : Core e t u r) (hs : 1 ≤ s) :
    speed e t r s / t ≤ limitSpeed t (e.A (r s)) ((r s - 1)/t) := by
  have ht := h.pos
  have hr := (h.region s (h.start.2.trans hs)).1
  have ha := e.A_pos hr.le
  have hd := D_pos e hr
  have hj := (h.jac_bounds (h.start.2.trans hs)).2
  have hh := (mul_le_of_le_one_left hd.le hj).trans (e.Dcore_upper hr.le)
  unfold speed limitSpeed
  unfold Exterior.allowance at hh
  rw [h.scale] at hh
  field_simp
  linarith only [hh]

theorem speed_quotient (h : Core e t u r) (hs : 1 ≤ s) (hb : s < b)
    (ha : e.A (r s) ≤ a) :
    ((r s-1)/t - (r b-1)/t)/(b-s) ≤ limitSpeed t a ((r s-1)/t) := by
  have ht := h.pos
  have hu := h.start.2.trans hs
  let k := limitSpeed t a ((r s-1)/t)
  have hh : -(r b-1)/t - k*b ≤ -(r s-1)/t - k*s := by
    apply anti (F := fun x => -(r x-1)/t-k*x) hb.le
      ((((h.cont.sub continuousOn_const).neg.div_const t).sub
        (continuousOn_const.mul continuousOn_id)).mono (fun _ hx => hu.trans hx.1))
    intro x hx hx'
    have hw := hu.trans hx.1.le
    have hr := (h.region x hw).1
    have hr' := (h.region s hu).1
    refine ⟨_, ((((h.ode x (hu.trans_lt hx.1) hx').sub_const 1).neg.div_const t).fun_sub
      ((hasDerivAt_id' x).const_mul k)),?_⟩
    rw [neg_neg,mul_one,sub_nonpos]
    apply (speed_upper h (hs.trans hx.1.le)).trans
    have hz : (r x-1)/t ≤ (r s-1)/t := div_le_div_of_nonneg_right
      (sub_le_sub_right (h.anti hu hw hx.1.le) _) ht.le
    have ha' := (e.lapse_mono hr.le hr'.le (h.anti hu hw hx.1.le)).trans ha
    have h₀ : 0 ≤ (r x-1)/t := div_nonneg (sub_nonneg.mpr hr.le) ht.le
    have h₁ : 0 ≤ a := (e.A_pos hr.le).le.trans ha'
    have h₂ := h₀.trans hz
    unfold k limitSpeed
    gcongr
  rw [div_le_iff₀ (sub_pos.mpr hb)]
  rw [neg_div,neg_div] at hh
  unfold k at hh
  linarith only [hh]

section Sequences
variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r : ℕ → ℝ → ℝ}

theorem moving_lapse (hl : CoreLimit e t)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (hr : ∀ s ≥ 1, Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s))) (he : 0 < ε) :
    Tendsto (fun n => (e n).A (1+ε*t n)) atTop (𝓝 AStar) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    obtain ⟨s,hs,hs'⟩ := ((eventually_ge_atTop (1:ℝ)).and (Z_limit.eventually_lt_const he)).exists
    obtain ⟨b,hb,hb'⟩ := slope_gap ha (zero_lt_one.trans_le hs)
    have hz := hr s hs
    have hu := (hz.sub (hr b (hs.trans hb.le))).div_const (b-s)
    have hw : Tendsto (fun n => limitSpeed (t n) a ((r n s-1)/t n)) atTop
        (𝓝 (4*π*Z s+a*(Z s)^2)) := by
      have hh := ((hz.const_mul (4*π)).add ((hz.pow 2).const_mul a)).add
        (((hl.cold.const_mul 4).mul (hz.pow 2)).mul ((hz.const_mul 7).const_add (4*π)))
      simp only [mul_zero,zero_mul,add_zero] at hh
      exact hh
    filter_upwards [h,hz.eventually_lt_const hs',hw.eventually_lt hu hb'] with n hn hv hh
    have ht := hn.pos
    have h₀ : 1 < 1+ε*t n := by linarith [mul_pos he ht]
    have hx : r n s ≤ 1+ε*t n := by rw [div_lt_iff₀ ht] at hv; linarith
    have hm := (e n).lapse_mono (hn.region s (hn.start.2.trans hs)).1.le h₀.le hx
    by_contra! hle
    exact hh.not_ge (speed_quotient hn hs hb (hm.trans hle))
  intro a ha
  have hh := hl.cold.const_mul ε
  rw [mul_zero] at hh
  filter_upwards [hl.fixed.eventually_lt_const ha,
    hh.eventually_lt_const (show (0:ℝ) < 1/100 by norm_num)] with n hn hx
  have ht := scale_pos hl.scale n
  exact lt_of_le_of_lt ((e n).lapse_mono
    (show 1 ≤ 1+ε*t n by linarith [mul_pos he ht])
    (show (1:ℝ) ≤ 101/100 by norm_num) (by linarith)) hn

end Sequences

end HawkingRadiation.Density
