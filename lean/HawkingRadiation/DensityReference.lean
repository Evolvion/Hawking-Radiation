import HawkingRadiation.DensityWeighted
import HawkingRadiation.DensityScale

/-! # Specializing to the actual smooth comparison family

The comparison sequence needs no separate assumptions on charge,
lapse or the profile at and beyond the optical switch. All three are
deduced from the construction of the smooth layer.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

structure RN (f : Exterior) : Prop extends Charged f where
  length : ∀ w ∈ Ioc (1:ℝ) (101/100), L f w = 2 * alpha f * (w-1) + f.τ

theorem rn_exterior {l d : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hd : d ∈ Ioc (0 : ℝ) (1/4)) : RN (Layer.exterior hl hd) := by
  let f := Layer.exterior hl hd
  have ha : alpha f = Layer.A l d 0 :=
    (Layer.core_region hl hd (r := 101/100) (by norm_num) (by norm_num)).2.1
  have hh (w : ℝ) (hw : w ∈ Ioc (1:ℝ) (101/100)) :=
    Layer.core_region hl hd (zero_lt_one.trans hw.1) (show w ≤ 3 by linarith [hw.2])
  have ht : f.τ = d * Layer.A l d 0 := Layer.exterior_temperature hl hd
  have hl' (w : ℝ) (hw : w ∈ Ioc (1:ℝ) (101/100)) :
      L f w = 2 * alpha f * (w-1) + f.τ := by
    have hx := zero_lt_one.trans hw.1
    have hpos : 0 ≤ 2*alpha f*(w-1) + f.τ :=
      add_nonneg (mul_nonneg (by have := alpha_pos f; positivity)
        (sub_nonneg.mpr hw.1.le)) f.temperature.1.le
    apply (sq_eq_sq₀ (L_pos f hw.1).le hpos).mp
    rw [L_sq f hw.1,ht,ha]
    change _ + 4*(w^2*(Layer.Ar l d w*(Layer.Ar l d w*Layer.Fr l d w))) = _
    rw [(hh w hw).1,(hh w hw).2.1,Layer.RN]
    field_simp
    ring
  refine ⟨⟨fun w hw => (hh w hw).2.1.trans ha.symm, ?_⟩,hl'⟩
  intro w hw
  have hx := zero_lt_one.trans hw.1
  change f.Jcore w = L f w
  rw [hl' w hw,ha,ht]
  change w * (Layer.Ar l d w * (1+2*(-Layer.Qr l d w/2)) +
    5*(Layer.Ar l d w * Layer.Fr l d w) - 4*(Layer.Ar l d w * Layer.Fr l d w)) = _
  rw [(hh w hw).2.2.1,(hh w hw).2.1,(hh w hw).1,Layer.RN]
  field_simp
  ring

theorem rn_reference : ∀ᶠ τ in 𝓝[>] (0:ℝ), RN (reference τ) := by
  filter_upwards [Layer.parameter_spec lStar_mem] with τ h
  rw [reference,Function.comp_apply,Layer.family_eq lStar_mem h.1]
  exact rn_exterior _ _

theorem alpha_reference : Tendsto (fun τ => alpha (reference τ)) (𝓝[>] (0:ℝ)) (𝓝 AStar) := by
  have h := (Layer.continuous_A lStar_mem 0).continuousAt.tendsto.comp
    (tendsto_nhdsWithin_iff.mp (Layer.parameter_tendsto lStar_mem)).1
  rw [Layer.A_zero lStar_mem] at h
  apply h.congr'
  filter_upwards [Layer.parameter_spec lStar_mem] with τ ht
  simp only [reference,Function.comp_apply,Layer.family_eq lStar_mem ht.1]
  exact (Layer.core_region lStar_mem ht.1 (r := 101/100) (by norm_num) (by norm_num)).2.1.symm

variable {f : Exterior} {t v s : ℝ} {R : ℝ → ℝ}

theorem RN.exp_y (hf : RN f) (ht : f.τ = 4*π*t) (hs : s ∈ Ioc (1:ℝ) (101/100)) :
    exp (4*π*y f s) - 1 = 4*π*t / (alpha f*(s-1)) := by
  have hp := alpha_pos f
  have hh := sub_pos.mpr hs.1
  have hτ := f.temperature.1
  have hl := L_pos f hs.1
  have h₀ := sub_pos.mpr (tau_lt_L f hs.1)
  unfold y
  rw [mul_div_cancel₀ _ (by positivity : 4*π ≠ 0),exp_log (by positivity),hf.length s hs,
    add_sub_cancel_right,← ht]
  field_simp
  ring

theorem RN.start (hf : RN f) (ht : f.τ = 4*π*t) :
    t/2 ≤ y f (101/100) ∧ y f (101/100) ≤ 100*t/alpha f := by
  have h : (101/100:ℝ) ∈ Ioc (1:ℝ) (101/100) := by constructor <;> norm_num
  have hp := alpha_pos f
  have hy := y_pos f h.1
  have hu : alpha f ≤ 1 := f.lapse_le_one h.1.le
  have hl : L f (101/100) ≤ 2 := by rw [hf.length _ h]; linarith [f.temperature.2]
  have hz := hf.exp_y ht h
  have hh := add_one_le_exp (4*π*y f (101/100))
  constructor
  · linarith only [yL_lower h.1 ht,mul_le_mul_of_nonneg_left hl hy.le]
  have hh' : 4*π * y f (101/100) ≤ 4*π*t / (alpha f*(101/100-1)) := by
    linarith only [hz,hh]
  field_simp at hh' ⊢
  linarith

theorem RN.radius (hf : RN f) (ht : f.τ = 4*π*t) (hs : s ∈ Ioc (1:ℝ) (101/100)) :
    (s-1)/t = 4*π / (alpha f*(exp (4*π*y f s)-1)) := by
  have hp := alpha_pos f
  have hh := sub_pos.mpr hs.1
  have hτ : 0 < t := pos_of_mul_pos_right (ht ▸ f.temperature.1 : 0 < 4*π*t) (by positivity)
  rw [hf.exp_y ht hs]
  field_simp

theorem Core.charged_bounds (h : Core f t v R) (hf : Charged f) (hs : 1 ≤ s) :
    y f (101/100)+(s-v)/(R 1)^2 ≤ y f (R s) ∧ y f (R s) ≤ y f (101/100)+(s-v) := by
  have hv := h.start.2.trans hs
  have hh (x : ℝ) (hx : x ∈ Ioo v s) (hx' : x ≠ 1) :
      HasDerivAt (fun z => y f (R z)) (jac R x) x := by
    have hg := h.dy hx.1 hx'
    have hw := h.region x hx.1.le
    rwa [hf.charge _ hw,div_self (L_pos f hw.1).ne',mul_one] at hg
  have hg (x : ℝ) (hx : v ≤ x) : 1/(R 1)^2 ≤ jac R x := by
    have hr := (h.region 1 h.start.2).1
    have hp := zero_lt_one.trans hr
    unfold Density.jac
    split
    · exact (div_le_one (by positivity)).mpr (one_le_pow₀ hr.le)
    next hu =>
      have hw := zero_lt_one.trans (h.region x hx).1
      exact div_le_div_of_nonneg_left zero_le_one (by positivity)
        (pow_le_pow_left₀ hw.le (h.anti h.start.2 hx (not_le.mp hu).le) 2)
  have hl : s/(R 1)^2-y f (R s) ≤ v/(R 1)^2-y f (R v) := by
    apply Density.anti (F := fun x => x/(R 1)^2-y f (R x)) hv
      (((continuousOn_id.div_const _).sub h.cy).mono Icc_subset_Ici_self)
    exact fun x hx hx' => ⟨_, ((hasDerivAt_id' x).div_const _).fun_sub (hh x hx hx'),
      sub_nonpos.mpr (hg x hx.1.le)⟩
  have hu : y f (R s)-s ≤ y f (R v)-v := by
    apply Density.anti (F := fun x => y f (R x)-x) hv
      ((h.cy.sub continuousOn_id).mono Icc_subset_Ici_self)
    exact fun x hx hx' => ⟨_, (hh x hx hx').fun_sub (hasDerivAt_id' x),
      sub_nonpos.mpr (h.jac_bounds hx.1.le).2⟩
  rw [h.top] at hl hu
  rw [sub_div]
  constructor <;> linarith

theorem Core.switch_bound (h : Core f t v R) (hf : RN f)
    {B : ℝ} (hb : 1 ≤ B) (hv : v ≤ B*t) :
    R 1 - 1 ≤ 2*B*t/alpha f := by
  have hb' := zero_lt_one.trans_le hb
  have hh : 1/(2*B)*v ≤ y f (101/100) := by
    apply le_trans _ (hf.start h.scale).1
    field_simp
    linarith only [hv]
  have hy : 1/(2*B) ≤ y f (R 1) := by
    simpa using h.y_lower hf.toCharged (show 1/(2*B) ≤ 1/2 by
      field_simp; linarith) hh h.start.2
  have hd := h.region 1 h.start.2
  have hw := hf.exp_y h.scale hd
  have hp := alpha_pos f
  have hx := sub_pos.mpr hd.1
  have he : 4*π*(1/(2*B)) ≤ 4*π*t/(alpha f*(R 1 - 1)) := by
    linarith only [hw,mul_le_mul_of_nonneg_left hy
      (show 0 ≤ 4*π by positivity),add_one_le_exp (4*π*y f (R 1))]
  field_simp at he ⊢
  linarith


section Sequences
variable {e f : ℕ → Exterior} {t u v : ℕ → ℝ} {r R : ℕ → ℝ → ℝ} {B ρ : ℝ}

theorem rn_profile (hl : CoreLimit e t)
    (h : ∀ᶠ n in atTop, Core (f n) (t n) (v n) (R n))
    (hf : ∀ᶠ n in atTop, RN (f n)) (ha : Tendsto (fun n => alpha (f n)) atTop (𝓝 AStar))
    (hb : 1 ≤ B) (hv : ∀ᶠ n in atTop, v n ≤ B*t n) :
    ∀ s ≥ 1, Tendsto (fun n => (R n s-1)/t n) atTop (𝓝 (Z s)) := by
  have ht := hl.cold
  have hv' : Tendsto v atTop (𝓝 0) := by
    have hu := ht.const_mul B
    rw [mul_zero] at hu
    exact tendsto_const_nhds.squeeze' hu (h.mono fun _ hn => hn.start.1.le) hv
  have hy : Tendsto (fun n => y (f n) (101/100)) atTop (𝓝 0) := by
    have hu := (ht.const_mul 100).div ha AStar_pos.ne'
    rw [mul_zero,zero_div] at hu
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ =>
      (y_pos _ (show (1:ℝ) < 101/100 by norm_num)).le)
    filter_upwards [h,hf] with n hn hfn
    exact (hfn.start hn.scale).2
  have hr : Tendsto (fun n => R n 1) atTop (𝓝 1) := by
    have hu := ((ht.const_mul (2*B)).div ha AStar_pos.ne').add_const 1
    rw [mul_zero,zero_div,zero_add] at hu
    apply tendsto_const_nhds.squeeze' hu (h.mono fun _ hn => (hn.region 1 hn.start.2).1.le)
    filter_upwards [h,hf,hv] with n hn hfn hvn
    exact sub_le_iff_le_add.mp (hn.switch_bound hfn hb hvn)
  intro x hx
  have hy' : Tendsto (fun n => y (f n) (R n x)) atTop (𝓝 x) := by
    have h₀ := (tendsto_const_nhds (x := x)).sub hv'
    have h₁ := hy.add (h₀.div (hr.pow 2) (by norm_num))
    have h₂ := hy.add h₀
    rw [sub_zero,one_pow,div_one,zero_add] at h₁
    rw [sub_zero,zero_add] at h₂
    exact h₁.squeeze' h₂ ((h.and hf).mono fun _ hn =>
      (hn.1.charged_bounds hn.2.toCharged hx).1) ((h.and hf).mono fun _ hn =>
      (hn.1.charged_bounds hn.2.toCharged hx).2)
  have hx' := zero_lt_one.trans_le hx
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*x by positivity))
  have hg := (tendsto_const_nhds (x := 4*π)).div
    (ha.mul ((Real.continuous_exp.continuousAt.tendsto.comp (hy'.const_mul (4*π))).sub_const 1)) (mul_pos AStar_pos hp).ne'
  apply hg.congr'
  filter_upwards [h,hf] with n hn hfn
  exact (hfn.radius hn.scale (hn.region x (hn.start.2.trans hx))).symm

private theorem initial (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (f n) (t n) (v n) (R n))
    (hf : ∀ᶠ n in atTop, RN (f n)) (ha : Tendsto (fun n => alpha (f n)) atTop (𝓝 AStar))
    (hb : 1 ≤ B) (hu : ∀ᶠ n in atTop, t n ≤ B*u n)
    (hv : ∀ᶠ n in atTop, v n ≤ B*t n) (hm : Matching e f t u v) :
    (∀ᶠ n in atTop, y (e n) (101/100) ≤ (2+(200/AStar+1)*B)*u n) ∧
    (∀ᶠ n in atTop, 1/(2*B)*v n ≤ y (f n) (101/100)) := by
  have hb' := zero_lt_one.trans_le hb
  have ha' := AStar_pos
  constructor
  · unfold Matching at hm
    filter_upwards [h,g,hf,hu,ha.eventually_const_lt (half_lt_self ha'),
      hm.eventually_lt_const zero_lt_one] with n hn gn hfn hun han hmn
    have hh := hn.start.1
    have hh' := gn.start.1
    have ht := hn.pos
    have hg : 1 ≤ 1 - log (max (u n) (v n)) :=
      by
        have hw := log_nonpos (show 0 ≤ max (u n) (v n) by positivity) (max_le hn.start.2 gn.start.2)
        linarith only [hw]
    have hz : y (e n) (101/100) - u n - (y (f n) (101/100) - v n) ≤ t n := by
      have hw : (y (e n) (101/100) - u n - (y (f n) (101/100) - v n))/t n ≤
          startError (e n) (f n) (t n) (u n) (v n) := le_max_left _ _
      have hx := hw.trans ((le_mul_of_one_le_right (le_max_right _ _) hg).trans hmn.le)
      rwa [div_le_iff₀ ht,one_mul] at hx
    have hx : y (f n) (101/100) ≤ 200/AStar * t n := by
      refine (hfn.start gn.scale).2.trans ?_
      apply (div_le_div_of_nonneg_left (by positivity) (half_pos ha') han.le).trans
      field_simp
      norm_num
    linarith only [hh,hh',hz,hx,mul_le_mul_of_nonneg_left hun
      (show 0 ≤ 200/AStar+1 by positivity)]
  filter_upwards [g,hf,hv] with n gn hfn hvn
  apply le_trans _ (hfn.start gn.scale).1
  field_simp
  linarith

/-- Inputs for the actual optical profiles. Rates of convergence on the
reference core are not part of these hypotheses. -/
structure Physical (e : ℕ → Exterior) (t u v : ℕ → ℝ) (r R : ℕ → ℝ → ℝ) : Prop where
  core : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n)
  ref : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n)
  scale : ∃ B : ℝ, 1 ≤ B ∧ (∀ᶠ n in atTop, t n ≤ B*u n) ∧ (∀ᶠ n in atTop, v n ≤ B*t n)
  matching : Matching e (fun n => reference (e n).τ) t u v
  profile : ∀ s ≥ 1, Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s))

theorem Physical.weighted (hp : Physical e t u v r R) (hl : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Weighted e t (fun n => max (u n) (v n))
      (fun n => alpha (reference (e n).τ) / alpha (e n))
      (fun n => speed (e n) (t n) (r n)) (fun n => speed (reference (e n).τ) (t n) (R n)) ρ := by
  obtain ⟨B,hb,hu,hv⟩ := hp.scale
  have ht := cold_scale hl.cold hl.scale
  have hf := ht.eventually rn_reference
  have ha := alpha_reference.comp ht
  obtain ⟨h₁,h₂⟩ := initial hp.core hp.ref hf ha hb hu hv hp.matching
  have hr := rn_profile hl hp.ref hf ha hb hv
  have hb' := zero_lt_one.trans_le hb
  have hh : Pair e (fun n => reference (e n).τ) t u v r R (2+(200/AStar+1)*B) (1/(2*B)) :=
    ⟨hp.core,hp.ref,hf.mono fun _ hn => hn.toCharged,
      le_add_of_nonneg_right (by have := AStar_pos; positivity),
      ⟨by positivity,by field_simp; linarith⟩,h₁,h₂,hp.matching,
      fun _ he => moving_lapse hl hp.core hp.profile he.1,
      Z,Z_cont,Z_limit,hp.profile,hr⟩
  exact hh.weighted hl hρ

end Sequences

end HawkingRadiation.Density
