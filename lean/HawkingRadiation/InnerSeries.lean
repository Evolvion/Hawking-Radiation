import HawkingRadiation.InnerSample

/-! # Sequence estimates for the actual incoming waves -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Transfer HawkingRadiation.Uniform

structure Base (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ : ℝ) : Prop where
  scale : ∀ᶠ n in atTop, (e n).τ = 4*π*t n
  floor : ∃ a : ℝ, 0 < a ∧ ∀ᶠ n in atTop, Floor ρ a (e n)
  spectrum : Spectrum.SpectralLimit (fun n => (e n).τ) (exteriorSpectrum ∘ e) muStar AStar

variable {e f : ℕ → Exterior} {t : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {ρ π₀ B : ℝ} {p : Prop}

theorem Control.samples (d : Control e t N ρ π₀ p) (c : CoreLimit f t)
    (h : Base e t ρ) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀) :
    ∃ B, 60 ≤ B ∧ ∀ᶠ n in atTop,
      Sample (e n) (t n) ρ π₀ d.b d.C (d.δ n) B (N n) p := by
  obtain ⟨a,ha,hf⟩ := h.floor
  have hc := path_limit (f := e) c hρ hπ h.scale ha hf
  let L := |π₀|+ρ/a
  have hu : ∀ᶠ n in atTop, startSeq ρ π₀ e t n ≤ L*t n := by
    filter_upwards [hf] with n hn
    rw [startSeq,startTime,mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (harmonic_bound π₀ ha hn (left_mem_Icc.mpr (by linarith)))) (scale_pos c.scale n).le
  obtain ⟨K,hK,hw⟩ := d.cost c h.scale hρ hπ h.spectrum hc hu
  let B := ρ + 1/a + π₀ + d.b + d.C + K
  have hb := d.bpos
  have hd := d.Cpos
  have hg := one_div_pos.mpr ha
  have hB : 60 ≤ B := by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg]
  have hp : 0 < B := by linarith only [hB]
  have hl := (c.log_small 7).const_mul ((B*7)^7)
  rw [mul_zero] at hl
  have hs := c.cold.sqrt.const_mul d.b
  rw [sqrt_zero,mul_zero] at hs
  refine ⟨B,hB,?_⟩
  filter_upwards [d.nonneg,d.bound,c.log_one,hc,hf,hw,hl.eventually_lt_const
    (by norm_num : (0:ℝ) < 1/100),hs.eventually_lt_const zero_lt_one,d.finite,d.disk]
    with n hn hd' hl' hc' hf' hw' hk hs' hN hD
  have ht := scale_pos c.scale n
  refine ⟨hc',hρ,by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg],?_,⟨hπ,by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg]⟩,?_,hl',
    ⟨hb,by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg]⟩,hs'.le,⟨hd,by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg]⟩,⟨hn,hd'⟩,
    hw'.trans (mul_le_mul_of_nonneg_right (by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg]) ht.le),hN,hD⟩
  · intro x hx
    apply le_trans _ (hf' x hx)
    rw [div_le_iff₀ hp]
    have hm : 1/a ≤ B := by unfold B; linarith only [hb,hd,hK,hρ,hπ,hg]
    linarith only [(div_le_iff₀ ha).mp hm]
  have hv : cap B (6*scaleLog (t n)) ≤ (B*7)*scaleLog (t n) := by
    unfold cap
    linarith only [mul_le_mul_of_nonneg_left hl' hp.le]
  have hh := pow_le_pow_left₀ (cap_pos hp (by linarith only [hl'] : 0 < 6*scaleLog (t n))).le hv 7
  rw [mul_pow] at hh
  exact (mul_le_mul_of_nonneg_right hh ht.le).trans (by simpa only [mul_assoc,mul_comm,mul_left_comm] using hk.le)

def errorSeq (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ π₀ : ℝ) (N : ℕ → ℝ → ℝ) (n : ℕ) :=
  discrepancy (e n) (t n) ρ π₀ (N n)

def momentSeq (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ π₀ : ℝ) (n : ℕ) :=
  linear (e n) (t n) ρ π₀

namespace Control

variable (d : Control e t N ρ π₀ p)

def remainderSeq (n : ℕ) :=
  afterPole (e n) (t n) ρ π₀ d.b (N n)

def smallSeq (n : ℕ) :=
  paidPole (e n) (t n) d.b (N n)

theorem low_limit (hs : ∀ᶠ n in atTop, Sample (e n) (t n) ρ π₀ d.b d.C (d.δ n) B (N n) p) :
    Tendsto (fun n => d.smallSeq n/(t n)^2) atTop (𝓝 0) := by
  have hh := d.small.const_mul (15000*B^22)
  rw [mul_zero] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [hs] with n hn
  rw [abs_div,abs_of_nonneg (sq_nonneg (t n)),← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn.pole_bound (sq_nonneg _)

theorem moment_limit (c : CoreLimit f t)
    (hs : ∀ᶠ n in atTop, Sample (e n) (t n) ρ π₀ d.b d.C (d.δ n) B (N n) p) :
    Tendsto (momentSeq e t ρ π₀) atTop (𝓝 0) := by
  have hh := c.cold.sqrt.const_mul (1/100+B)
  rw [sqrt_zero,mul_zero] at hh
  apply tendsto_const_nhds.squeeze' hh (hs.mono fun _ hn => hn.linear_nonneg)
  filter_upwards [hs] with n hn
  have ht := hn.core.pos
  have ht' := sqrt_pos.mpr ht
  apply (first_bound hn.core ht').trans
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right hn.cost ht'.le)).trans_eq
  field_simp
  rw [sq_sqrt ht.le]
  ring

theorem envelope_bound
    (hs : ∀ᶠ n in atTop, Sample (e n) (t n) ρ π₀ d.b d.C (d.δ n) B (N n) p) :
    ∀ᶠ n in atTop, |errorSeq e t ρ π₀ N n - d.smallSeq n| ≤
      (∫ k in Ioi 0, envelope B k)*((t n)^2 + t n*(t n+d.δ n/d.C)*momentSeq e t ρ π₀ n) := by
  filter_upwards [hs] with n hn
  rw [errorSeq,smallSeq,← hn.identity.2,← integral_mul_const,← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le ((envelope_integrable B).mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs]
  exact hn.bound_error hk

end Control

theorem Control.first_order (d : Control e t N ρ π₀ p)
    (c : CoreLimit f t) (h : Base e t ρ) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀) :
    Tendsto (fun n => errorSeq e t ρ π₀ N n/t n) atTop (𝓝 0) := by
  obtain ⟨B,hB,hs⟩ := d.samples c h hρ hπ
  have hp : 0 < B := by linarith
  let W := ∫ k in Ioi 0, envelope B k
  have hw : 0 ≤ W := setIntegral_nonneg measurableSet_Ioi fun _ hk => (envelope_pos hp hk).le
  have hc := (d.low_limit hs).mul c.cold
  have hl := ((c.cold.add ((d.moment_limit c hs).const_mul 2)).const_mul W).add hc.abs
  rw [mul_zero,add_zero,mul_zero,mul_zero,abs_zero,add_zero] at hl
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hl (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [hs,d.envelope_bound hs,c.cold.eventually_lt_const zero_lt_one] with n hn he ht
  have hh : d.δ n/d.C ≤ 1 := (div_le_one hn.Cpos).mpr hn.drift.2
  have ht' := hn.core.pos
  have h₀ : 0 ≤ W*t n*momentSeq e t ρ π₀ n := mul_nonneg (mul_nonneg hw ht'.le) hn.linear_nonneg
  have hv := abs_sub_le (errorSeq e t ρ π₀ N n) (d.smallSeq n) 0
  rw [sub_zero,sub_zero] at hv
  change _ ≤ W*(t n + 2*momentSeq e t ρ π₀ n) + |d.smallSeq n/(t n)^2 * t n|
  rw [show d.smallSeq n/(t n)^2 * t n = d.smallSeq n/t n by field_simp,
    abs_div,abs_div,abs_of_pos ht']
  field_simp
  unfold W at *
  linarith only [hv,he,mul_le_mul_of_nonneg_right (show t n+d.δ n/d.C ≤ 2 by linarith only [ht,hh]) h₀]

end HawkingRadiation.Inner
