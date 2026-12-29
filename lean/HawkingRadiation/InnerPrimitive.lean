import HawkingRadiation.InnerLate

/-! # A varying source integrated against the optical displacement

The integral of a test of order z against (r(z)-1)/t is reduced to
the already controlled optical density by a single integration by parts.
The primitive, frozen at the upper endpoint, is of order min(1,z²).
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Throat

private def primitive (u b : ℝ) (F : ℝ → ℝ) (v : ℝ) :=
  ∫ z in u..min v b, F z

section

variable {e : Exterior} {t u b C : ℝ} {r F : ℝ → ℝ}

private theorem prim_cont (hb : u ≤ b) (hc : ContinuousOn F (Icc u b)) :
    ContinuousOn (primitive u b F) (Ici u) := by
  have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
    (a := u) (b := b) (f := F) (by rw [uIcc_of_le hb]; exact hc.integrableOn_Icc)
  rw [uIcc_of_le hb] at hh
  exact hh.comp ((continuous_id.min continuous_const).continuousOn)
    (fun x hx => ⟨le_min hx hb,min_le_right x b⟩)

private theorem prim_bound (hu : 0 < u) (hb : b ∈ Icc u 1) (hC : 0 ≤ C)
    (hf : ∀ z ∈ Icc u b, |F z| ≤ C*z) (v : ℝ) (hv : u < v) :
    ‖primitive u b F v‖ ≤ C * Density.weight v := by
  have hx := le_min hv.le hb.1
  have hz : min v b ≤ ramp v := le_min ((min_le_right v b).trans hb.2) (min_le_left _ _)
  have he : ∀ z ∈ uIoc u (min v b), ‖F z‖ ≤ C*ramp v := by
    rw [uIoc_of_le hx]
    intro z h
    rw [Real.norm_eq_abs]
    exact (hf z ⟨h.1.le,h.2.trans (min_le_right _ _)⟩).trans
      (mul_le_mul_of_nonneg_left (h.2.trans hz) hC)
  have hp := ramp_nonneg (hu.trans hv).le
  have hh := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hh
  rw [← ramp_sq (hu.trans hv).le,sq,← mul_assoc]
  exact hh.trans (mul_le_mul_of_nonneg_left ((sub_le_self _ hu.le).trans hz) (mul_nonneg hC hp))

private theorem prim_identity (h : Core e t u r) (hb : b ∈ Icc u 1)
    (hc : ContinuousOn F (Icc u b)) :
    (∫ z in u..b, F z*(r z-1)) =
      ∫ z in Ioi u, primitive u b F z * speed e t r z := by
  let G (z : ℝ) := ∫ x in u..z, F x
  have hg : ContinuousOn G (Icc u b) := by
    have hh := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (a := u) (b := b) (f := F) (by rw [uIcc_of_le hb.1]; exact hc.integrableOn_Icc)
    rw [uIcc_of_le hb.1] at hh
    exact hh
  have hd (z : ℝ) (hz : z ∈ Ioo u b) : HasDerivAt G (F z) z := by
    have hh := hc.mono Ioo_subset_Icc_self
    exact intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Icc_subset_Icc_right hz.2.le)).intervalIntegrable_of_Icc hz.1.le)
      (hh.stronglyMeasurableAtFilter isOpen_Ioo z hz) (hh.continuousAt (isOpen_Ioo.mem_nhds hz))
  have hr : ContinuousOn (fun z => r z-1) (Icc u b) := (h.cont.mono (show Icc u b ⊆ Ici u from Icc_subset_Ici_self)).sub
    (continuousOn_const (c := (1:ℝ)))
  have hi : IntervalIntegrable (fun z => F z*(r z-1)) volume u b := (hc.mul hr).intervalIntegrable_of_Icc hb.1 (μ := volume)
  have hj := IntegrableOn.continuousOn_mul_of_subset hg
    ((h.exact_mass le_rfl).1.mono_set Ioc_subset_Ioi_self)
    isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self
  have hj' := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).mpr hj
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1
    (f := fun z => G z*(r z-1)) (hg.mul hr)
    (fun z hz => by
      apply ((hd z hz).fun_mul ((h.ode z hz.1 (hz.2.trans_le hb.2).ne).sub_const 1)).congr_deriv
      ring) (hi.sub hj')
  rw [intervalIntegral.integral_sub hi hj',intervalIntegral.integral_of_le hb.1
    (f := fun z => G z * speed e t r z),show G u = 0 by simp [G],zero_mul,sub_zero] at he
  obtain ⟨hk,ht⟩ := h.exact_mass hb.1
  have ha : EqOn (fun z => primitive u b F z * speed e t r z)
      (fun z => G z * speed e t r z) (Ioc u b) := by
    intro z hz
    simp only [primitive,G,min_eq_left hz.2]
  have hl : EqOn (fun z => primitive u b F z * speed e t r z)
      (fun z => G b * speed e t r z) (Ioi b) := by
    intro z hz
    simp only [primitive,G,min_eq_right (show b ≤ z from le_of_lt hz)]
  rw [← Ioc_union_Ioi_eq_Ioi hb.1,setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hj.congr_fun ha.symm measurableSet_Ioc)
    (IntegrableOn.congr_fun (hk.const_mul (G b)) hl.symm measurableSet_Ioi),
    setIntegral_congr_fun measurableSet_Ioc ha,setIntegral_congr_fun measurableSet_Ioi hl,
    integral_const_mul,← Density.tail,ht]
  linarith only [he]

end

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r F : ℕ → ℝ → ℝ} {b C : ℝ} {G : ℝ → ℝ}

private theorem prim_limit (hu : Tendsto u atTop (𝓝 0)) (hb : b ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ᶠ n in atTop, 0 < u n ∧ ContinuousOn (F n) (Icc (u n) b))
    (hf : ∀ᶠ n in atTop, ∀ z ∈ Icc (u n) b, |F n z| ≤ C*z)
    (hl : ∀ z > 0, Tendsto (fun n => F n z) atTop (𝓝 (G z)))
    (v : ℝ) (hv : 0 < v) :
    Tendsto (fun n => primitive (u n) b (F n) v) atTop (𝓝 (primitive 0 b G v)) := by
  let X (n : ℕ) := (Ioc (u n) b).indicator (F n)
  have hvb := lt_min hv hb.1
  have hh : Tendsto (fun n => ∫ z in Ioc 0 (min v b), X n z)
      atTop (𝓝 (∫ z in Ioc 0 (min v b), G z)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
    · filter_upwards [hc] with n hn
      have hh : AEStronglyMeasurable (X n) volume := (aestronglyMeasurable_indicator_iff measurableSet_Ioc).mpr
        ((hn.2.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      exact hh.restrict
    · filter_upwards [hf] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      unfold X
      by_cases h : z ∈ Ioc (u n) b
      · rw [indicator_of_mem h,Real.norm_eq_abs]
        exact (hn z (Ioc_subset_Icc_self h)).trans (mul_le_of_le_one_right hC (h.2.trans hb.2))
      rw [indicator_of_notMem h,norm_zero]
      exact hC
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
    apply (hl z hz.1).congr'
    filter_upwards [hu.eventually_lt_const hz.1] with n hn
    exact (indicator_of_mem (show z ∈ Ioc (u n) b from
      ⟨hn,hz.2.trans (min_le_right _ _)⟩) _).symm
  unfold primitive
  rw [intervalIntegral.integral_of_le hvb.le]
  apply hh.congr'
  filter_upwards [hu.eventually_lt_const hvb,hc] with n hn hp
  unfold X
  have he : Ioc 0 (min v b) ∩ Ioc (u n) b = Ioc (u n) (min v b) := by
    ext z
    exact ⟨fun h => ⟨h.2.1,h.1.2⟩,
      fun h => ⟨⟨hp.1.trans h.1,h.2⟩,⟨h.1,h.2.trans (min_le_right _ _)⟩⟩⟩
  rw [intervalIntegral.integral_of_le hn.le,setIntegral_indicator measurableSet_Ioc,he]

def integrated (b : ℝ) (G : ℝ → ℝ) :=
  ∫ v in Ioi 0, (W v / AStar) * (∫ z in (0:ℝ)..min v b, G z)

theorem displacement_limit (h : Sharp e t u r) (hb : b ∈ Ioc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ᶠ n in atTop, ContinuousOn (F n) (Icc (u n) b))
    (hf : ∀ᶠ n in atTop, ∀ z ∈ Icc (u n) b, |F n z| ≤ C*z)
    (hl : ∀ z > 0, Tendsto (fun n => F n z) atTop (𝓝 (G z))) :
    Tendsto (fun n => (∫ z in u n..b, F n z*(r n z-1))/t n)
      atTop (𝓝 (integrated b G)) := by
  have hu := h.start.eventually_lt_const hb.1
  have hh := h.test hC (f := fun n => primitive (u n) b (F n))
    (by filter_upwards [hu,hc] with n hn hf'
        exact ((prim_cont hn.le hf').mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi)
    (by filter_upwards [hu,h.profile,hf] with n hn hp hf'
        exact prim_bound hp.start.1 ⟨hn.le,hb.2⟩ hC hf')
    (prim_limit h.start hb hC ((h.profile.and hc).mono (fun _ x => ⟨x.1.start.1,x.2⟩)) hf hl)
  apply hh.congr'
  filter_upwards [hu,hc,h.profile] with n hn hf' hp
  rw [prim_identity hp ⟨hn.le,hb.2⟩ hf',← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  simp only [smul_eq_mul]
  ring

/-! # The common first variation of the real adjoint wave

Harmonic propagation up to s=1 is followed by fixed-frequency
propagation of the attenuated coordinate r²V. The jump of coordinates
contributes the two explicit radius terms in the limiting rotation.
-/

def earlyTurn (k θ s : ℝ) :=
  -integrated s (fun z => 4*k*sin (k*z)*sin (θ-k*z))

def lateTurn (k θ s : ℝ) :=
  ∫ z in Ioi 0, (W z / AStar) * ((Ioc 1 s).indicator
    (fun z => 2*sin (k*z)*cos (θ-k*z)) z)

def variation (k s : ℝ) :=
  if s ≤ 1 then earlyTurn k (k*s) s
  else earlyTurn k (k*s) 1 + 2*Z 1*sin (k*1)*cos (k*s-k*1) -
    lateTurn k (k*s) s - 2*Z s*sin (k*s)

structure RowLimit (e : ℕ → Exterior) (t u : ℕ → ℝ) (r : ℕ → ℝ → ℝ)
    (k ρ π₀ : ℝ) (m : ℕ → ℝ) (q : ℝ) (δ : ℕ → ℝ) : Prop where
  sharp : Sharp e t u r
  data : ∀ n, Setup (e n) (t n) (u n) k ρ π₀ (m n) q (δ n) (r n)
  drift : Tendsto δ atTop (𝓝 0)

namespace RowLimit

variable {e : ℕ → Exterior} {t u m δ : ℕ → ℝ} {r : ℕ → ℝ → ℝ} {k ρ π₀ q s : ℝ}
    (h : RowLimit e t u r k ρ π₀ m q δ)
    (w : ∀ n, Row (e n) (t n) k ρ (m n))

include h

theorem free (hs : 0 < s) :
    Tendsto (fun n => (w n).V (r n s)) atTop (𝓝 (sin (k*s))) := by
  have ht := h.sharp.limit.cold
  have hu := ((ht.const_mul (300*q^11)).mul_const (ramp s)).add ((ht.const_mul q).mul h.drift)
  rw [mul_zero,zero_mul,mul_zero,add_zero] at hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards [h.sharp.start.eventually_lt_const hs] with n hn
  rw [Real.norm_eq_abs]
  exact (h.data n).error (w n) hn.le

theorem launch (θ : ℝ) :
    Tendsto (fun n => rotate k θ (u n) ((w n).A (r n (u n))) ((w n).V (r n (u n)))/t n)
      atTop (𝓝 0) := by
  have hh := (h.sharp.limit.cold.const_mul (20*q^11)).add (h.drift.const_mul q)
  rw [mul_zero,mul_zero,add_zero] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards with n
  have ht := (h.data n).core.pos
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact ((h.data n).launch_error (w n) θ).trans_eq (by ring)

theorem shift :
    Tendsto (fun n => (m n-k*t n*π₀)/t n) atTop (𝓝 0) := by
  have hh := (h.sharp.limit.cold.const_mul (q^3)).add (h.drift.const_mul q)
  rw [mul_zero,mul_zero,add_zero] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards with n
  have ht := (h.data n).core.pos
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact (h.data n).offset.trans_eq (by ring)

theorem early (θ : ℝ) (hs : s ∈ Ioc (0:ℝ) 1) :
    Tendsto (fun n => rotate k θ s ((w n).A (r n s)) ((w n).V (r n s))/t n)
      atTop (𝓝 (earlyTurn k θ s)) := by
  let F (n : ℕ) (z : ℝ) := k*(r n z^3+r n z^2+r n z+1)*(w n).V (r n z)*sin (θ-k*z)
  let G (z : ℝ) := 4*k*sin (k*z)*sin (θ-k*z)
  have hc : ∀ᶠ n in atTop, ContinuousOn (F n) (Icc (u n) s) := by
    filter_upwards with n
    have hr := (h.data n).core.cont
    have hv := (h.data n).cv (w n)
    apply ContinuousOn.mono _ Icc_subset_Ici_self
    unfold F
    fun_prop
  have hp := (h.data 0).pos
  have hb : ∀ᶠ n in atTop, ∀ z ∈ Icc (u n) s, |F n z| ≤ 105*q^4*z := by
    filter_upwards with n
    intro z hz
    have hx := (h.data n).source (w n) (show z ∈ Icc (u n) 1 from ⟨hz.1,hz.2.trans hs.2⟩)
    have hm := sub_pos.mpr ((h.data n).core.region z hz.1).1
    apply le_of_mul_le_mul_right _ hm
    rw [← abs_of_pos hm,← abs_mul]
    rw [show F n z*(r n z-1) = k*(r n z^4-1)*(w n).V (r n z)*sin (θ-k*z) by
      unfold F; ring,abs_mul,abs_of_pos hm]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans (hx.trans_eq (by ring))
  have hl (z : ℝ) (hz : 0 < z) : Tendsto (fun n => F n z) atTop (𝓝 (G z)) := by
    have hr := h.sharp.collapse hz
    have hh := ((((hr.pow 3).add (hr.pow 2)).add hr).add_const 1).const_mul k
    have hi := (hh.mul (h.free w hz)).mul_const (sin (θ-k*z))
    norm_num at hi
    simpa only [F,G,mul_comm k 4] using hi
  have hd := displacement_limit h.sharp hs (by positivity : 0 ≤ 105*q^4) hc hb hl
  have ht := (h.launch w θ).sub hd
  rw [zero_sub] at ht
  apply ht.congr'
  filter_upwards [h.sharp.start.eventually_lt_const hs.1] with n hn
  rw [(h.data n).harmonic_identity (w n) θ ⟨hn.le,hs.2⟩,sub_div]
  congr 2
  exact intervalIntegral.integral_congr (fun z _ => by unfold F; ring)

theorem late (θ : ℝ) (s : ℝ) :
    Tendsto (fun n => (∫ z in Ioc 1 s, 2*r n z*(w n).V (r n z)*cos (θ-k*z)*
      speed (e n) (t n) (r n) z)/t n) atTop (𝓝 (lateTurn k θ s)) := by
  let F (n : ℕ) (z : ℝ) := 2*r n z*(w n).V (r n z)*cos (θ-k*z)
  let G (z : ℝ) := 2*sin (k*z)*cos (θ-k*z)
  have hl := h.sharp.test (by norm_num : (0:ℝ) ≤ 5)
    (f := fun n => (Ioc 1 s).indicator (F n)) (g := (Ioc 1 s).indicator G) (by
      filter_upwards with n
      have hr := (h.data n).core.cont
      have hv := (h.data n).cv (w n)
      have hc : ContinuousOn (F n) (Ici (u n)) := by unfold F; fun_prop
      exact ((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).indicator
        measurableSet_Ioc) (by
      filter_upwards with n
      intro z _
      by_cases hz : z ∈ Ioc (1:ℝ) s
      · rw [indicator_of_mem hz,Real.norm_eq_abs,Density.weight,min_eq_left (one_le_pow₀ hz.1.le),mul_one]
        exact (h.data n).late_source (w n) θ hz.1.le
      rw [indicator_of_notMem hz,norm_zero]
      exact mul_nonneg (by norm_num) (Density.weight_nonneg _)) (by
      intro z hz
      by_cases hx : z ∈ Ioc (1:ℝ) s
      · simp only [indicator_of_mem hx,F,G]
        have hh := (((h.sharp.collapse hz).const_mul 2).mul (h.free w hz)).mul_const (cos (θ-k*z))
        rw [mul_one] at hh
        exact hh
      simp only [indicator_of_notMem hx]
      exact tendsto_const_nhds)
  apply hl.congr'
  filter_upwards with n
  let V (z : ℝ) := F n z * speed (e n) (t n) (r n) z / t n
  have hh : (∫ z in Ioi (u n), (Ioc 1 s).indicator V z) = ∫ z in Ioc 1 s, V z := by
    have hu := (h.data n).core.start.2
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hu))]
  rw [← integral_div]
  refine Eq.trans ?_ hh
  apply setIntegral_congr_fun measurableSet_Ioi
  intro z _
  by_cases hx : z ∈ Ioc (1:ℝ) s
  · simp only [indicator_of_mem hx,smul_eq_mul]
    unfold V
    ring
  simp only [indicator_of_notMem hx,smul_zero]

theorem change (hs : 0 < s) :
    Tendsto (fun n => (r n s^2*(w n).V (r n s) - (w n).V (r n s))/t n)
      atTop (𝓝 (2*Z s*sin (k*s))) := by
  have hh := (((h.sharp.collapse hs).add_const 1).mul (h.sharp.radius hs)).mul (h.free w hs)
  rw [one_add_one_eq_two] at hh
  apply hh.congr'
  filter_upwards with n
  ring

theorem V_limit (hs : 0 < s) :
    Tendsto (fun n => ((w n).V (r n s)-sin (k*s))/t n)
      atTop (𝓝 (variation k s)) := by
  unfold variation
  split_ifs with hs'
  · simpa only [rotate_V] using h.early w (k*s) ⟨hs,hs'⟩
  have hh := (((h.early w (k*s) (right_mem_Ioc.mpr zero_lt_one)).add
    ((h.change w zero_lt_one).mul_const (cos (k*s-k*1)))).sub (h.late w (k*s) s)).sub
      (h.change w hs)
  apply hh.congr'
  filter_upwards with n
  have he := (h.data n).late_identity (w n) (k*s) (le_of_not_ge hs')
  rw [rotate_V] at he
  unfold rotate at *
  linear_combination -(1/t n)*he

end RowLimit

end HawkingRadiation.Inner
