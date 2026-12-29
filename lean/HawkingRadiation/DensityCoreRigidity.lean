import HawkingRadiation.DensityCoreWindow

/-! # The optical radius limit from saturation of the leading inner cost

The argument uses a scalar Fatou comparison and the lower bound for
the averaged phase. It does not need strong convergence of the fields
or any assumption on the lapse inside the last t of radial distance.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

open Throat Transfer

def scaled (e : Exterior) (t u : ℝ) (r : ℝ → ℝ) :=
  power u phaseMean (speed e t r) / t

def target := (12*π - 2*Support.seriesMoment) / AStar

def paid (e : Exterior) (t u : ℝ) (r : ℝ → ℝ) (s : ℝ) :=
  (Ioi u).indicator (fun z => 2 * phaseMean z * (speed e t r z / t)) s

def ideal (s : ℝ) := 2 * phaseMean s * (W s / AStar)

theorem ideal_integrable : IntegrableOn ideal (Ioi 0) := by
  unfold ideal
  simp_rw [← mul_div_assoc]
  exact leading_integrable.div_const _

theorem ideal_total : (∫ s in Ioi 0, ideal s) = target := by
  unfold ideal target
  simp_rw [← mul_div_assoc]
  rw [integral_div,leading_integral]

section Single
variable {e : Exterior} {t u s b : ℝ} {r : ℝ → ℝ}

theorem Core.paid_nonneg (h : Core e t u r) (s : ℝ) : 0 ≤ paid e t u r s := by
  unfold paid
  by_cases hs : s ∈ Ioi u
  · rw [indicator_of_mem hs]
    have ht := h.pos
    have hh := h.speed_pos (le_of_lt hs)
    have hw := (phase_kernel.bound s).1
    positivity
  rw [indicator_of_notMem hs]

private theorem Core.paid_local (h : Core e t u r) :
    IntegrableOn (fun s => 2*phaseMean s*(speed e t r s/t)) (Ioi u) ∧
    (∫ s in Ioi u, 2*phaseMean s*(speed e t r s/t)) ≤ scaled e t u r := by
  have hp := h.profile le_rfl (le_refl (1/100))
  have hi := (hp.term_integrable phase_kernel).div_const t
  have hh (s : ℝ) (hs : s ∈ Ioi u) :
      0 ≤ 2*phaseMean s*(speed e t r s/t) ∧
      2*phaseMean s*(speed e t r s/t) ≤ term phaseMean (speed e t r) s / t := by
    have hg := h.speed_pos (le_of_lt hs)
    have hf := (phase_kernel.bound s).1
    have ht := h.pos
    constructor
    · positivity
    rw [term,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ ht.le
    apply mul_le_mul_of_nonneg_right _ hg.le
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_right (hp.range (le_of_lt hs)).1))
  have hj : IntegrableOn (fun s => 2*phaseMean s*(speed e t r s/t)) (Ioi u) := by
    apply Integrable.mono' hi (((phase_kernel.measurable.aestronglyMeasurable.const_mul 2).mul
      ((hp.integrable.div_const t).aestronglyMeasurable)))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Pi.mul_apply,norm_of_nonneg (hh s hs).1]
    exact (hh s hs).2
  exact ⟨hj, by
    unfold scaled power
    rw [← integral_div]
    exact setIntegral_mono_on hj hi measurableSet_Ioi (fun s hs => (hh s hs).2)⟩

theorem Core.paid_integrable (h : Core e t u r) : IntegrableOn (paid e t u r) (Ioi 0) :=
  (h.paid_local.1.integrable_indicator measurableSet_Ioi).integrableOn

theorem Core.paid_total (h : Core e t u r) :
    (∫ x in Ioi 0, paid e t u r x) ≤ scaled e t u r := by
  unfold paid
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi h.start.1.le)]
  exact h.paid_local.2

theorem Core.paid_tail (h : Core e t u r) (hs : u ≤ s) :
    (2*(bandWeight/18*weight s)) * ((r s-1)/t) ≤ scaled e t u r := by
  let c := 2*(bandWeight/18*weight s)
  have ht := h.pos
  have hw := h.exact_mass hs
  have h₀ := h.start.1.trans_le hs
  have hg : (∫ x in Ioi s, c*(speed e t r x/t)) ≤ ∫ x in Ioi s, paid e t u r x := by
    apply setIntegral_mono_on ((hw.1.div_const _).const_mul _) (h.paid_integrable.mono_set
      (Ioi_subset_Ioi h₀.le)) measurableSet_Ioi
    intro x hx
    have hx' := hs.trans_lt (show s < x from hx)
    rw [paid,indicator_of_mem (show x ∈ Ioi u from hx')]
    apply mul_le_mul_of_nonneg_right _ (div_pos (h.speed_pos hx'.le) ht).le
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (weight_mono h₀.le (le_of_lt hx)) (div_nonneg bandWeight_pos.le
        (by norm_num))).trans (phase_lower (h.start.1.trans hx').le)) (by norm_num)
  rw [integral_const_mul,integral_div,← tail,hw.2] at hg
  exact hg.trans ((setIntegral_mono_set h.paid_integrable
    (Eventually.of_forall h.paid_nonneg) (Eventually.of_forall fun _ hx =>
      Ioi_subset_Ioi h₀.le hx)).trans h.paid_total)

theorem Core.secant (h : Core e t u r) (hb : u ≤ b) (hs : b ≤ s) :
    y e (r s) ≤ y e (r b) + (r b)^6 * (s-b) := by
  let k := (r b)^6
  have hh : y e (r s)-k*s ≤ y e (r b)-k*b := by
    apply Density.anti (F := fun x => y e (r x)-k*x) hs
      ((h.cy.sub (continuousOn_const.mul continuousOn_id)).mono
        (fun _ hx => hb.trans hx.1))
    intro x hx hx'
    have hw := hb.trans hx.1.le
    have hu := h.region x hw
    have hL := L_pos e hu.1
    have hj : e.Jcore (r x) / L e (r x) ≤ k := by
      rw [div_le_iff₀ hL]
      exact (J_upper e hu.1).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (zero_lt_one.trans hu.1).le (h.anti hb hw hx.1.le) 6) hL.le)
    have hz := h.jac_bounds hw
    refine ⟨_, (h.dy (hb.trans_lt hx.1) hx').fun_sub
      ((hasDerivAt_id' x).const_mul k), sub_nonpos.mpr ?_⟩
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left hj (by linarith [hz.1])).trans
      (mul_le_of_le_one_left (by unfold k; positivity) hz.2)
  unfold k at hh
  linarith only [hh]

theorem Core.speed_floor (h : Core e t u r) (hs : u ≤ s) :
    jac r s * W (max (y e (r s)) s) / alpha e ≤ speed e t r s / t := by
  have ht := h.pos
  have hw := h.region s hs
  have ha := e.A_pos hw.1.le
  have ha' := e.lapse_mono hw.1.le (show (1:ℝ) ≤ 101/100 by norm_num) hw.2
  have hp := alpha_pos e
  have hy := y_pos e hw.1
  have hz : 0 < max (y e (r s)) s := hy.trans_le (le_max_left _ _)
  have hj : 0 ≤ jac r s := by linarith [(h.jac_bounds hs).1]
  have h₀ := W_pos hz
  have h₁ : W (max (y e (r s)) s) ≤ W (y e (r s)) := by
    have hh := W_diff hy hz (le_refl 0) (sub_nonpos.mpr (le_max_left _ _))
    linarith only [hh]
  rw [h.speed_eq hs,show (t*W (y e (r s))*jac r s / e.A (r s))/t =
    jac r s*W (y e (r s)) / e.A (r s) by field_simp]
  exact (div_le_div_of_nonneg_left (by positivity) ha ha').trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hj) ha.le)

end Single

structure Sharp (e : ℕ → Exterior) (t u : ℕ → ℝ) (r : ℕ → ℝ → ℝ) : Prop where
  limit : CoreLimit e t
  profile : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n)
  start : Tendsto u atTop (𝓝 0)
  initial : Tendsto (fun n => y (e n) (101/100)) atTop (𝓝 0)
  ceiling : Lower (fun n => -scaled (e n) (t n) (u n) (r n)) (-target)

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r : ℕ → ℝ → ℝ} {s : ℝ}

theorem Sharp.collapse (h : Sharp e t u r) (hs : 0 < s) :
    Tendsto (fun n => r n s) atTop (𝓝 1) := by
  let c := 2*(bandWeight/18*weight s)
  have hc : 0 < c := by
    have := bandWeight_pos
    unfold c weight
    exact mul_pos (by norm_num) (mul_pos (by positivity) (lt_min zero_lt_one (by positivity)))
  have ht := ((h.limit.cold.const_mul (target+1)).div_const c).add_const 1
  rw [mul_zero,zero_div,zero_add] at ht
  apply tendsto_const_nhds.squeeze' ht
  · filter_upwards [h.profile,h.start.eventually_lt_const hs] with n hn hu
    exact (hn.region s hu.le).1.le
  filter_upwards [h.profile,h.start.eventually_lt_const hs,h.ceiling (-(target+1))
    (by linarith)] with n hn hu hh
  have h₁ : c*((r n s-1)/t n) ≤ target+1 := (hn.paid_tail hu.le).trans (neg_lt_neg_iff.mp hh).le
  rw [← mul_div_assoc,div_le_iff₀ hn.pos] at h₁
  rw [← sub_le_iff_le_add,le_div_iff₀ hc,mul_comm (r n s-1)]
  exact h₁

theorem Sharp.y_upper (h : Sharp e t u r) (hs : 0 < s) :
    Tendsto (fun n => max (y (e n) (r n s)) s) atTop (𝓝 s) := by
  refine tendsto_order.mpr ⟨fun _ hx => Eventually.of_forall fun _ =>
    hx.trans_le (le_max_right _ _),?_⟩
  intro b hb
  obtain ⟨δ,hδ,hδ'⟩ := exists_between (lt_min hs (sub_pos.mpr hb))
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hδ'
  have hu := ((h.initial.add_const (2*δ)).add (((h.collapse hδ).pow 6).mul_const (s-δ)))
  filter_upwards [h.profile,h.start.eventually_lt_const hδ,hu.eventually_lt_const
    (show 0 + 2*δ + (1:ℝ)^6*(s-δ) < b by linarith)] with n hn hv hn'
  have hh := hn.secant (le_refl _) hv.le
  rw [hn.top] at hh
  apply max_lt _ hb
  have hg : (101/100:ℝ)^6 * (δ-u n) ≤ 2*δ := by linarith [hn.start.1]
  linarith only [hh,hg,hn',hn.secant hv.le h₁.le]

theorem Sharp.floor (h : Sharp e t u r) (hs : 0 < s) :
    Lower (fun n => paid (e n) (t n) (u n) (r n) s) (ideal s) := by
  have hj : Tendsto (fun n => jac (r n) s) atTop (𝓝 1) := by
    by_cases hw : s ≤ 1
    · simp [jac,hw]
    have hg := (tendsto_const_nhds (x := (1:ℝ))).div ((h.collapse hs).pow 2) (by norm_num)
    simpa [jac,hw,Pi.div_def] using hg
  have hk := ((dW hs).choose_spec.1.continuousAt.tendsto.comp (h.y_upper hs))
  have hz := (((hj.mul hk).div h.limit.fixed AStar_pos.ne').const_mul (2*phaseMean s))
  rw [one_mul] at hz
  apply (Lower.of_tendsto hz).mono
  filter_upwards [h.profile,h.start.eventually_lt_const hs] with n hn hu
  rw [paid,indicator_of_mem (show s ∈ Ioi (u n) from hu)]
  exact mul_le_mul_of_nonneg_left (hn.speed_floor hu.le)
    (mul_nonneg (by norm_num) (phase_kernel.bound _).1)

theorem Sharp.l1 (h : Sharp e t u r) :
    Tendsto (fun n => ∫ s in Ioi 0,
      |paid (e n) (t n) (u n) (r n) s - ideal s|) atTop (𝓝 0) := by
  let G (n : ℕ) := paid (e n) (t n) (u n) (r n)
  let F (n : ℕ) (s : ℝ) := min (G n s) (ideal s)
  have hc : ∀ᶠ n in atTop, IntegrableOn (F n) (Ioi 0) :=
    h.profile.mono fun _ hn => hn.paid_integrable.inf ideal_integrable
  have h₀ : ∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Ioi 0), ‖F n s‖ ≤ |ideal s| := by
    filter_upwards [h.profile] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hh := W_pos hs
    have ha := AStar_pos
    have hk := (phase_kernel.bound s).1
    have hg : 0 ≤ ideal s := by unfold ideal; positivity
    rw [norm_of_nonneg (show 0 ≤ F n s from le_min (hn.paid_nonneg s) hg),abs_of_nonneg hg]
    exact min_le_right _ _
  have h₁ : ∀ᵐ s ∂volume.restrict (Ioi 0), Tendsto (fun n => F n s) atTop (𝓝 (ideal s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    apply tendsto_order.mpr
    exact ⟨fun y hy => (h.floor hs y hy).mono fun _ hn => lt_min hn hy,
      fun _ hy => Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_right _ _) hy⟩
  have hh := tendsto_integral_filter_of_dominated_convergence (fun s => |ideal s|)
    (hc.mono fun _ hn => hn.aestronglyMeasurable) h₀ ideal_integrable.abs h₁
  rw [ideal_total] at hh
  apply tendsto_order.mpr
  refine ⟨fun _ hy => Eventually.of_forall fun _ => hy.trans_le
    (integral_nonneg (fun _ => abs_nonneg _)),?_⟩
  intro b hb
  filter_upwards [h.profile,hc,hh.eventually_const_lt (show target-b/4 < target by linarith),
    h.ceiling (-(target+b/4)) (by linarith)] with n hn hfn hh' hbound
  have hi : IntegrableOn (G n) (Ioi 0) := hn.paid_integrable
  have hw (s : ℝ) : |G n s - ideal s| = G n s + ideal s - 2*F n s := by
    unfold F
    rcases le_total (G n s) (ideal s) with hx|hx
    · rw [min_eq_left hx,abs_of_nonpos (sub_nonpos.mpr hx)]; ring
    rw [min_eq_right hx,abs_of_nonneg (sub_nonneg.mpr hx)]; ring
  change (∫ s in Ioi 0, |G n s - ideal s|) < b
  simp_rw [hw]
  have hsum : IntegrableOn (fun s => G n s + ideal s) (Ioi 0) := hi.add ideal_integrable
  have hdbl : IntegrableOn (fun s => 2 * F n s) (Ioi 0) := hfn.const_mul 2
  rw [integral_sub hsum hdbl,integral_add hi ideal_integrable,
    integral_const_mul,ideal_total]
  have hpaid : (∫ s in Ioi 0, G n s) ≤ scaled (e n) (t n) (u n) (r n) := hn.paid_total
  linarith only [hh',hbound,hpaid,hb]

theorem ideal_mass (hs : 0 < s) :
    IntegrableOn (fun x => W x/AStar) (Ioi s) ∧ (∫ x in Ioi s, W x/AStar) = Z s := by
  have hc := (dZ hs).neg.continuousAt.continuousWithinAt (s := Ici s)
  have hd (x : ℝ) (hx : x ∈ Ioi s) : HasDerivAt (-Z) (W x/AStar) x := by
    have hp := hs.trans hx
    have ha := AStar_pos
    have hh := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*x by positivity))
    apply (dZ hp).neg.congr_deriv
    unfold W Z
    field_simp
    ring
  have hp (x : ℝ) (hx : x ∈ Ioi s) : 0 ≤ W x/AStar :=
    div_nonneg (W_pos (hs.trans hx)).le AStar_pos.le
  exact ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp Z_limit.neg,
    by simpa using integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp Z_limit.neg⟩

/-- In particular, no post-switch convergence has to be supplied. -/
theorem Sharp.radius (h : Sharp e t u r) (hs : 0 < s) :
    Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s)) := by
  let c := 2*(bandWeight/18*weight s)
  have hc : 0 < c := by
    have := bandWeight_pos
    unfold c weight
    exact mul_pos (by norm_num) (mul_pos (by positivity) (lt_min zero_lt_one (by positivity)))
  have ht := h.l1.div_const c
  rw [zero_div] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [h.profile,h.start.eventually_lt_const hs] with n hn hu
  let G := paid (e n) (t n) (u n) (r n)
  let H := speed (e n) (t n) (r n)
  obtain ⟨hi,he⟩ := hn.exact_mass hu.le
  obtain ⟨hj,hj'⟩ := ideal_mass hs
  have hw : IntegrableOn (fun x => |G x - ideal x|) (Ioi 0) :=
    (hn.paid_integrable.sub ideal_integrable).abs
  have hh : (∫ x in Ioi s, c * |H x/t n - W x/AStar|) ≤
      ∫ x in Ioi s, |G x - ideal x| := by
    apply setIntegral_mono_on ((((hi.div_const (t n)).sub hj).abs).const_mul c)
      (hw.mono_set (Ioi_subset_Ioi hs.le)) measurableSet_Ioi
    intro x hx
    have hx' : u n < x := hu.trans hx
    have hm : c ≤ 2*phaseMean x := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (weight_mono hs.le (le_of_lt hx))
        (div_nonneg bandWeight_pos.le (by norm_num))).trans (phase_lower (hs.trans hx).le))
      (by norm_num)
    simp only [Pi.sub_apply,G,ideal,paid]
    rw [indicator_of_mem (show x ∈ Ioi (u n) from hx'),← mul_sub,abs_mul,
      abs_of_pos (hc.trans_le hm)]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hh' : (∫ x in Ioi s, |G x - ideal x|) ≤ ∫ x in Ioi 0, |G x - ideal x| :=
    setIntegral_mono_set hw (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => Ioi_subset_Ioi hs.le hx)
  rw [integral_const_mul] at hh
  have hq : (∫ x in Ioi s, H x/t n - W x/AStar) = (r n s-1)/t n - Z s := by
    unfold H
    rw [integral_sub (hi.div_const (t n)) hj,integral_div,← tail,he,hj']
  rw [Real.norm_eq_abs,← hq,le_div_iff₀ hc,mul_comm (|_|)]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc.le).trans (hh.trans hh')

end HawkingRadiation.Density
