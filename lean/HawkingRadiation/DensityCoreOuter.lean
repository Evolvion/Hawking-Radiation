import HawkingRadiation.DensityCoreLeading

/-! # The short radial interval and the mismatch of the optical starts -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

/-- Contribution between the fixed radial cut and d. The function p
is optical time divided by t, so the exact phase is evaluated at t p. -/
def radial (ρ t : ℝ) (p : ℝ → ℝ) :=
  ∫ r in Ioc (101/100) ρ, 2 * phaseMean (t*p r) * r^3

def radialLimit (ρ : ℝ) (P : ℝ → ℝ) :=
  ∫ r in Ioc (101/100) ρ, 2 * ((P r)^2 * phaseRatio 0) * r^3

def full (ρ t : ℝ) (p : ℝ → ℝ) (e : Exterior) (u : ℝ) (r : ℝ → ℝ) :=
  power u phaseMean (speed e t r) + radial ρ t p

/-- These interval conditions are imposed before computing either
power. No rate of convergence of the two optical starts is needed. -/
structure Outer (t u : ℕ → ℝ) (p : ℕ → ℝ → ℝ) (P : ℝ → ℝ) (ρ B : ℝ) : Prop where
  start : ∀ᶠ n in atTop, u n = t n*p n (101/100) ∧ 1 ≤ p n (101/100)
  cont : ∀ᶠ n in atTop, ContinuousOn (p n) (Icc (101/100) ρ)
  bound : ∀ᶠ n in atTop, ∀ x ∈ Icc (101/100) ρ, |p n x| ≤ B
  limit : ∀ x ∈ Icc (101/100) ρ, Tendsto (fun n => p n x) atTop (𝓝 (P x))

variable {ρ B : ℝ}

section Radial
variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {p : ℕ → ℝ → ℝ} {P : ℝ → ℝ}

theorem Outer.range (hp : Outer t u p P ρ B) (hl : CoreLimit e t) (hρ : 60 ≤ ρ) :
    ∀ᶠ n in atTop, t n ≤ u n ∧ u n ≤ B*t n := by
  filter_upwards [hp.start,hp.bound] with n hn hb
  have ht := (scale_pos hl.scale n).le
  rw [hn.1]
  exact ⟨le_mul_of_one_le_right ht hn.2, by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (hb _ ⟨le_rfl,by linarith⟩)) ht⟩

theorem Outer.start_limit (hp : Outer t u p P ρ B) (hl : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => u n/t n) atTop (𝓝 (P (101/100))) := by
  apply (hp.limit _ ⟨le_rfl,by linarith⟩).congr'
  filter_upwards [hp.start] with n hn
  rw [hn.1,mul_div_cancel_left₀ _ (scale_pos hl.scale n).ne']

theorem Outer.radial_limit (hp : Outer t u p P ρ B) (hl : CoreLimit e t) :
    Tendsto (fun n => radial ρ (t n) (p n)/(t n)^2) atTop (𝓝 (radialLimit ρ P)) := by
  let F (n : ℕ) (x : ℝ) := 2 * phaseMean (t n*p n x) * x^3/(t n)^2
  have hF (n : ℕ) (x : ℝ) :
      F n x = 2*((p n x)^2 * phaseRatio (t n*p n x))*x^3 := by
    have ht := scale_pos hl.scale n
    unfold F
    rw [phase_formula_ratio]
    field_simp
  have hm : ∀ᶠ n in atTop, AEStronglyMeasurable (F n)
      (volume.restrict (Ioc (101/100) ρ)) := by
    filter_upwards [hp.cont] with n hn
    have hh : ContinuousOn (F n) (Icc (101/100) ρ) := by
      simp_rw [funext (hF n)]
      exact (continuousOn_const.mul ((hn.pow 2).mul
        (phaseRatio_cont.comp_continuousOn (continuousOn_const.mul hn)))).mul
          (continuousOn_id.pow 3)
    exact (hh.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  let K := 2*kernelBound*B^2*ρ^3
  have hb : ∀ᶠ n in atTop, ∀ᵐ x ∂volume.restrict (Ioc (101/100) ρ), ‖F n x‖ ≤ K := by
    filter_upwards [hp.bound] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx' : 0 < x := by linarith [hx.1]
    have ht := scale_pos hl.scale n
    have hk := kernelBound_pos
    have hh := phase_kernel.bound (t n*p n x)
    have hu : phaseMean (t n*p n x) ≤ kernelBound*(t n*B)^2 := by
      refine hh.2.trans (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans ?_) hk.le)
      rw [mul_pow,mul_pow,← sq_abs (p n x)]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) (hn _ (Ioc_subset_Icc_self hx)) 2) (sq_nonneg _)
    have h₀ := hh.1
    unfold F K
    rw [norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
      (pow_le_pow_left₀ hx'.le hx.2 3) (by positivity) (by positivity)).trans_eq (by ring)
  have hc : ∀ᵐ x ∂volume.restrict (Ioc (101/100) ρ),
      Tendsto (fun n => F n x) atTop (𝓝 (2*((P x)^2*phaseRatio 0)*x^3)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hu := hp.limit x (Ioc_subset_Icc_self hx)
    have ht := hl.cold.mul hu
    rw [zero_mul] at ht
    simp_rw [hF]
    exact (((hu.pow 2).mul (phaseRatio_cont.continuousAt.tendsto.comp ht)).const_mul 2).mul_const _
  simp only [radial,← integral_div]
  exact tendsto_integral_filter_of_dominated_convergence (fun _ => K)
    hm hb (integrableOn_const measure_Ioc_lt_top.ne) hc
end Radial

section Gap
variable {e : Exterior} {t u s b : ℝ} {r : ℝ → ℝ}

theorem Core.speed_ceiling (h : Core e t u r) (hs : u ≤ s) :
    speed e t r s ≤ 4/t := by
  have ht := h.pos
  have hr := h.region s hs
  have hA := e.A_pos hr.1.le
  have hg := e.g_nonneg hr.1.le
  have hp := D_pos e hr.1
  have hw : e.g (r s) ≤ 1 := by
    have hh := (e.speed_bounds hr.1).2
    have hr' := zero_lt_one.trans hr.1
    exact (hh.1.trans hh.2).trans (sub_le_self _ (by positivity))
  have hz : e.Dcore (r s) ≤ 4*e.A (r s) := by
    have hh : (r s)^2 ≤ 4 := by nlinarith [hr.1,hr.2]
    exact (mul_le_mul hh (mul_le_of_le_one_right hA.le hw)
      (mul_nonneg hA.le hg) (by norm_num)).trans le_rfl
  unfold speed
  have hi := (mul_le_of_le_one_left hp.le (h.jac_bounds hs).2).trans hz
  field_simp
  linarith only [hi]

private def gapFactor (B : ℝ) := 2*kernelBound*B^2*cubic (1/100)*4

theorem Core.short_gap (h : Core e t u r) (hb : u ≤ b) (hb' : b ≤ B*t) :
    |power u phaseMean (speed e t r) - power b phaseMean (speed e t r)| ≤
      (b-u)*(gapFactor B*t) := by
  have ht := h.pos
  have hp := h.profile le_rfl (le_refl (1/100))
  have hi := hp.term_integrable phase_kernel
  have hl := hi.mono_set (show Ioc u b ⊆ Ioi u from Ioc_subset_Ioi_self)
  have hr := hi.mono_set (Ioi_subset_Ioi hb)
  unfold power
  rw [← Ioc_union_Ioi_eq_Ioi hb,setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hl hr,add_sub_cancel_right]
  have hw : (∫ x in Ioc u b, |term phaseMean (speed e t r) x|) ≤
      ∫ _x in Ioc u b, gapFactor B*t := by
    apply setIntegral_mono_on hl.abs (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
    intro x hx
    have hx' := h.start.1.trans hx.1
    have hg := h.speed_pos hx.1.le
    have hk := kernelBound_pos
    have hf := phase_kernel.bound x
    have hu : phaseMean x ≤ kernelBound*(B*t)^2 := hf.2.trans
      (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans
        (pow_le_pow_left₀ hx'.le (hx.2.trans hb') 2)) hk.le)
    have hm := hp.range hx.1.le
    have hc := cubic_nonneg hm.1
    have ha := hf.1
    unfold term gapFactor
    rw [abs_of_nonneg (by positivity)]
    apply (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hu (by norm_num))
      (cubic_le hm) hc (by positivity)) (h.speed_ceiling hx.1.le)
        hg.le (by have := cubic_nonneg (show (0:ℝ) ≤ 1/100 by norm_num); positivity)).trans_eq
    field_simp
  rw [setIntegral_const,Real.volume_real_Ioc_of_le hb,smul_eq_mul] at hw
  exact abs_integral_le_integral_abs.trans hw
end Gap

variable {e f : ℕ → Exterior} {t u v : ℕ → ℝ} {r R p q : ℕ → ℝ → ℝ} {P : ℝ → ℝ}

theorem Outer.common_limit (hp : Outer t u p P ρ B) (hl : CoreLimit e t)
    (hρ : 60 ≤ ρ) (h : ∀ᶠ n in atTop, Core (f n) (t n) (u n) (r n))
    (hv : ∀ᶠ n in atTop, u n ≤ v n ∧ v n ≤ B*t n)
    (hv' : Tendsto (fun n => v n/t n) atTop (𝓝 (P (101/100)))) :
    Tendsto (fun n => (full ρ (t n) (p n) (f n) (u n) (r n) -
      power (v n) phaseMean (speed (f n) (t n) (r n)))/(t n)^2) atTop
        (𝓝 (radialLimit ρ P)) := by
  let G (n : ℕ) := (power (u n) phaseMean (speed (f n) (t n) (r n)) -
    power (v n) phaseMean (speed (f n) (t n) (r n)))/(t n)^2
  have hh : Tendsto G atTop (𝓝 0) := by
    have hu := (hv'.sub (hp.start_limit hl hρ)).mul_const (gapFactor B)
    rw [sub_self,zero_mul] at hu
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [h,hv] with n hn hvn
    have ht := hn.pos
    simp only [G,abs_div,abs_of_nonneg (sq_nonneg (t n))]
    apply (div_le_div_of_nonneg_right (hn.short_gap hvn.1 hvn.2) (sq_nonneg _)).trans_eq
    field_simp
  have hu := hh.add (hp.radial_limit hl)
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards with n
  unfold G full
  ring

theorem radial_common (hp : Outer t u p P ρ B) (hq : Outer t v q P ρ B)
    (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n)) :
    Tendsto (fun n => (full ρ (t n) (p n) (e n) (u n) (r n) -
      power (max (u n) (v n)) phaseMean (speed (e n) (t n) (r n)) -
      ratio (e n)*(full ρ (t n) (q n) (reference (e n).τ) (v n) (R n) -
      power (max (u n) (v n)) phaseMean (speed (reference (e n).τ) (t n) (R n))))/(t n)^2)
      atTop (𝓝 0) := by
  have hb : ∀ᶠ n in atTop, max (u n) (v n) ≤ B*t n :=
    ((hp.range hl hρ).and (hq.range hl hρ)).mono fun _ hn => max_le hn.1.2 hn.2.2
  have hw : Tendsto (fun n => max (u n) (v n)/t n) atTop (𝓝 (P (101/100))) := by
    have hx := (hp.start_limit hl hρ).max (hq.start_limit hl hρ)
    rw [max_self] at hx
    apply hx.congr'
    filter_upwards with n
    have ht := (scale_pos hl.scale n).le
    rcases le_total (u n) (v n) with h|h
    · rw [max_eq_right h,max_eq_right (div_le_div_of_nonneg_right h ht)]
    rw [max_eq_left h,max_eq_left (div_le_div_of_nonneg_right h ht)]
  have hx := hp.common_limit hl hρ h
    (hb.mono fun _ hn => ⟨le_max_left _ _,hn⟩) hw
  have hy := hq.common_limit hl hρ g
    (hb.mono fun _ hn => ⟨le_max_right _ _,hn⟩) hw
  have hz : Tendsto (fun n => ratio (e n)) atTop (𝓝 1) := by
    have hz := (alpha_reference.comp (cold_scale hl.cold hl.scale)).div
      hl.fixed AStar_pos.ne'
    rw [div_self AStar_pos.ne'] at hz
    exact hz
  have hu := hx.sub (hz.mul hy)
  rw [one_mul,sub_self] at hu
  apply hu.congr'
  filter_upwards with n
  ring

end HawkingRadiation.Density
