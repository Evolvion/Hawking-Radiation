import HawkingRadiation.EndpointCore
import HawkingRadiation.Minimum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! # Transporting the sharp inner estimate

Before reaching the matter layer the simpler quantity L suffices. Its
two competing branches have the same one-sided derivative lower bound
whenever they are active. Integration of the derivative of their
monotone minimum retains the full weighted lapse cost.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Exterior

open Support

variable {a b : ℝ} {F G : ℝ → ℝ}

private theorem min_branch {r d y ε : ℝ} (hd : HasDerivAt F d r)
    (hy : y ≤ F r) (ha : y = F r → 0 ≤ d) (he : 0 < ε) :
    ∀ᶠ s in 𝓝[>] r, y+ε*r < F s+ε*s := by
  rcases hy.eq_or_lt with h|h
  · rw [h]
    exact Envelope.tilted_growth hd (ha h) he
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hd.continuousAt.eventually_const_lt h)] with s hs h'
    exact add_lt_add h' (mul_lt_mul_of_pos_left hs he)

private theorem compare_min (hab : a ≤ b) (hf : ContinuousOn F (Icc a b))
    (hg : ContinuousOn G (Icc a b))
    (h : ∀ r ∈ Ico a b, ∃ d k, HasDerivAt F d r ∧ HasDerivAt G k r ∧
      (F r ≤ G r → 0 ≤ d) ∧ (G r ≤ F r → 0 ≤ k)) :
    min (F a) (G a) ≤ min (F b) (G b) := by
  apply Envelope.compare (p := fun _ => 0) (F := fun r _ => min (F r) (G r))
    (u := 0) hab (fun _ _ => le_rfl) _ _ ⟨le_rfl, le_rfl⟩ (fun _ _ => le_rfl)
  · have hm : MapsTo (@Prod.fst ℝ ℝ) (Icc a b ×ˢ Icc (0:ℝ) 1) (Icc a b) := fun _ hz => hz.1
    exact (hf.inf hg).comp continuousOn_fst hm
  · intro r hr _ _ _ ε he
    obtain ⟨d,k,hd,hk,hF,hG⟩ := h r hr
    have hu := min_branch hd (min_le_left (F r) (G r))
      (fun heq => hF (heq ▸ min_le_right _ _)) he
    have hv := min_branch hk (min_le_right (F r) (G r))
      (fun heq => hG (heq ▸ min_le_left _ _)) he
    filter_upwards [hu,hv] with s h₁ h₂
    exact ⟨0, ⟨le_rfl, le_rfl⟩, by rw [← min_add_add_right (F s)]; exact lt_min h₁ h₂⟩

variable (e : Exterior) {l ρ : ℝ}

theorem low_mono : MonotoneOn e.low (Ioc 1 (101/100)) := by
  intro x hx y hy hxy
  have h₁ : ∀ r ∈ Icc x y, 1 < r := fun _ hr => hx.1.trans_le hr.1
  have hc₁ : ContinuousOn e.load (Icc x y) := fun r hr =>
    (e.dload (h₁ r hr)).continuousAt.continuousWithinAt
  have hc₂ : ContinuousOn e.cut (Icc x y) := fun r hr =>
    (e.dcut (h₁ r hr)).continuousAt.continuousWithinAt
  apply compare_min hxy hc₁ hc₂
  intro r hr
  have hr' := h₁ r (Ico_subset_Icc_self hr)
  have hu := mul_nonneg (sqrt_nonneg (e.f r)) (e.U_nonneg hr')
  exact ⟨_,_,e.dload hr',e.dcut hr',
    fun h => hu.trans (e.load_active hr' (hr.2.le.trans hy.2) h),
    fun h => hu.trans (e.cut_active hr' h)⟩

private theorem active_derivative {r d : ℝ} (hd : HasDerivAt F d r)
    (hg : DifferentiableAt ℝ G r) (h : ∀ x, G x ≤ F x) (he : G r = F r) :
    deriv G r = d := by
  have hm : IsLocalMin (fun x => F x - G x) r := by
    filter_upwards with x
    change F r - G r ≤ F x - G x
    rw [he, sub_self]
    exact sub_nonneg.mpr (h x)
  exact (sub_eq_zero.mp (hm.hasDerivAt_eq_zero (hd.fun_sub hg.hasDerivAt))).symm

theorem low_deriv {r : ℝ} (hr : 1 < r) (hb : r ≤ 101/100)
    (h : DifferentiableAt ℝ e.low r) :
    √(e.f r) * deriv e.A r ≤ deriv e.low r := by
  have hu := e.U_nonneg hr
  have hv : deriv e.A r ≤ e.U r := by
    rw [(e.dA hr).deriv]
    change e.A r * e.U r / r ≤ e.U r
    rw [div_le_iff₀ (by linarith : 0 < r)]
    exact (mul_le_of_le_one_left hu (e.lapse_le_one hr.le)).trans
      (le_mul_of_one_le_right hu hr.le)
  refine (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)).trans ?_
  rcases le_total (e.load r) (e.cut r) with h'|h'
  · rw [active_derivative (e.dload hr) h (fun _ => min_le_left _ _) (min_eq_left h')]
    exact e.load_active hr hb h'
  · rw [active_derivative (e.dcut hr) h (fun _ => min_le_right _ _) (min_eq_right h')]
    exact e.cut_active hr h'

/-- The ordinary weighted cost, integrated in the radial coordinate. -/
def innerCost (a : ℝ) : ℝ := ∫ r in a..(101/100), √(e.f r) * deriv e.A r

theorem innerCost_nonneg (ha : 1 < a) (hb : a ≤ 101/100) : 0 ≤ e.innerCost a := by
  apply intervalIntegral.integral_nonneg hb
  intro r hr
  have hr' := ha.trans_le hr.1
  rw [(e.dA hr').deriv]
  exact mul_nonneg (sqrt_nonneg _) (div_nonneg
    (mul_nonneg (e.A_pos hr'.le).le (e.U_nonneg hr')) (by linarith))

/-- The monotone-function estimate for the integral of a derivative
suffices. Neither branch-switch regularity nor continuity of A' is needed. -/
theorem innerCost_le (ha : 1 < a) (hb : a ≤ 101/100) :
    e.innerCost a ≤ e.low (101/100) - e.low a := by
  have hregion : Icc a (101/100) ⊆ Ioc (1:ℝ) (101/100) :=
    fun _ hr => ⟨ha.trans_le hr.1, hr.2⟩
  have hu : uIcc a (101/100) ⊆ Ici (1:ℝ) := by
    rw [uIcc_of_le hb]
    exact fun _ hr => (hregion hr).1.le
  have hm := e.low_mono.mono hregion
  have hm' : MonotoneOn e.low (uIcc a (101/100)) := by rwa [uIcc_of_le hb]
  have hi := (e.lapse_mono.mono hu).intervalIntegrable_deriv.continuousOn_mul
    (e.cf.mono hu).sqrt
  have hw := hm'.intervalIntegral_deriv_mem_uIcc
  rw [uIcc_of_le (sub_nonneg.mpr (hm (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb) hb))] at hw
  refine le_trans (intervalIntegral.integral_mono_ae_restrict hb hi hm'.intervalIntegrable_deriv ?_) hw.2
  have hAE : ∀ᵐ r ∂volume.restrict (Icc a (101/100)), r ∈ Ioo a (101/100) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hAE, hm.ae_differentiableWithinAt measurableSet_Icc] with r hr hd
  exact e.low_deriv (ha.trans hr.1) hr.2.le (hd.differentiableAt (Icc_mem_nhds hr.1 hr.2))

theorem gain_le (ha : 1 < a) (hb : a ≤ 101/100) :
    2 - e.allowance a / e.A a + e.innerCost a ≤ e.L (101/100) (e.Z (101/100)) := by
  linarith only [e.innerCost_le ha hb, e.low_lower ha,
    e.low_le_maxLoad (show (1:ℝ) < 101/100 by norm_num)]

private theorem K_mono (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    MonotoneOn (K l) (Icc (0:ℝ) (1/4)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
  · exact fun _ hc => (hasDerivAt_K hl hc).continuousAt.continuousWithinAt
  · exact fun _ hc => (hasDerivAt_K hl (interior_subset hc)).differentiableAt.differentiableWithinAt
  · intro c hc
    rw [(hasDerivAt_K hl (interior_subset hc)).deriv]
    linarith only [(kappa_bounds hl (interior_subset hc)).1]

private theorem log_bound {x β p : ℝ} (hx : 1 ≤ x) (hx' : x ≤ 3) (hb : 0 ≤ β)
    (hp : 0 ≤ p) (h : 2 - β + p ≤ x) :
    log 2 - log x ≤ β/2 + β^2/2 - p/3 := by
  have hx0 := zero_lt_one.trans_le hx
  rw [← log_div (by norm_num) hx0.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ hx0]
  linarith only [h, mul_le_mul_of_nonneg_left h hb,
    mul_le_mul_of_nonneg_left hx (sq_nonneg β), mul_le_mul_of_nonneg_left hx' hp,
    mul_nonneg hb hp]

/-- A fully finite version, retaining the nonnegative defect at the
outer end of the short interval as well as the weighted inner cost. The error is explicit even when the horizon lapse is small. -/
theorem endpoint_defect (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (ha : 1 < a) (hb : a ≤ 101/100) :
    e.innerCost a/3 +
      (log (e.Mg ρ) - e.score l (101/100) (e.Z (101/100))) ≤
    slack l (e.Mg ρ) (e.A (101/100)) + (e.allowance a / e.A a)/2 +
      (e.allowance a / e.A a)^2/2 := by
  have hr : (1:ℝ) ≤ 101/100 := by norm_num
  have hw : e.Z (101/100) ∈ Icc 0 (e.Z (101/100)) := ⟨e.Z_nonneg _,le_rfl⟩
  have hx : 1 ≤ e.L (101/100) (e.Z (101/100)) :=
    (e.mass_ge_one hr).trans (le_add_of_nonneg_right (div_nonneg hw.1 (by norm_num)))
  have hx' := (e.L_bounds hr hw).2.trans (show 2*(101/100:ℝ) ≤ 3 by norm_num)
  have hc := e.c_mem hr hw
  have hk := K_mono hl hc (right_mem_Icc.mpr (by norm_num)) hc.2
  have h := e.gain_le ha hb
  have hg := log_bound hx hx' (div_pos (e.allowance_pos ha.le) (e.A_pos ha.le)).le
    (e.innerCost_nonneg ha hb) h
  unfold slack score
  linarith only [hg,hk]

/-- No upper bound on the mass is needed for this particular trial value. -/
theorem endpoint_score (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hρ : 60 ≤ ρ) :
    e.score l (101/100) (e.Z (101/100)) ≤ log (e.Mg ρ) := by
  have hr : (1:ℝ) < 101/100 := by norm_num
  have hw : e.Z (101/100) ∈ Icc 0 (e.Z (101/100)) := ⟨e.Z_nonneg _,le_rfl⟩
  rcases le_total (e.Mg ρ) 3 with hM|hM
  · exact e.finite_support_sharp hl hr (by linarith) hw hρ hM
  have hc := e.c_mem hr.le hw
  have hk := K_mono hl (left_mem_Icc.mpr (by norm_num)) hc hc.1
  rw [K_zero] at hk
  have hL := log_le_log (e.L_pos hr.le hw.1)
    (show e.L (101/100) (e.Z (101/100)) ≤ e.Mg ρ by linarith [(e.L_bounds hr.le hw).2])
  have ha := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ l by linarith [hl.1])
    (log_nonpos (e.A_pos hr.le).le (e.lapse_le_one hr.le))
  unfold score
  linarith only [hk,hL,ha]

theorem endpoint_slack (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (ha : 1 < a) (hb : a ≤ 101/100) (hρ : 60 ≤ ρ) :
    0 ≤ slack l (e.Mg ρ) (e.A (101/100)) + (e.allowance a / e.A a)/2 +
      (e.allowance a / e.A a)^2/2 := by
  linarith only [e.endpoint_defect (ρ := ρ) hl ha hb,
    e.innerCost_nonneg ha hb, e.endpoint_score hl hρ]

end HawkingRadiation.Exterior
