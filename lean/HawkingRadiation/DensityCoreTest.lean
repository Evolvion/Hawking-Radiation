import HawkingRadiation.DensityCoreBootstrap

/-! # Tests of the rescaled radial measure

The leading saturation forces convergence against varying complex
tests of size O(min(1,s²)). The bound includes all fixed-frequency
phase kernels and bounded tests supported away from zero.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

open Throat Transfer

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem pair_limit {p : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {B : ℝ}
    {f : ℕ → ℝ → E} {g : ℝ → E}
    (hp : ∀ᶠ n in atTop, IntegrableOn (p n) (Ioi 0))
    (hq : IntegrableOn q (Ioi 0))
    (hl : Tendsto (fun n => ∫ s in Ioi 0, |p n s - q s|) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (volume.restrict (Ioi 0)))
    (hb : ∀ᶠ n in atTop, ∀ s > 0, ‖f n s‖ ≤ B)
    (hf : ∀ s > 0, Tendsto (fun n => f n s) atTop (𝓝 (g s))) :
    Tendsto (fun n => ∫ s in Ioi 0, p n s • f n s)
      atTop (𝓝 (∫ s in Ioi 0, q s • g s)) := by
  let d (n : ℕ) (s : ℝ) := (p n s - q s) • f n s
  have item (a : ℝ → ℝ) (ha : IntegrableOn a (Ioi 0)) {n : ℕ}
      (h : AEStronglyMeasurable (f n) (volume.restrict (Ioi 0)))
      (h' : ∀ s > 0, ‖f n s‖ ≤ B) :
      IntegrableOn (fun s => a s • f n s) (Ioi 0) := by
    apply Integrable.mono' (ha.abs.mul_const B) (ha.aestronglyMeasurable.smul h)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    change ‖a s • f n s‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h' s hs) (abs_nonneg _)
  have he : Tendsto (fun n => ∫ s in Ioi 0, d n s) atTop (𝓝 0) := by
    have hu := hl.mul_const B
    rw [zero_mul] at hu
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => norm_nonneg _)
    filter_upwards [hp,hb] with n hn hn'
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le ((hn.sub hq).abs.mul_const B)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    unfold d
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hn' s hs) (abs_nonneg _)
  have hi : Tendsto (fun n => ∫ s in Ioi 0, q s • f n s) atTop
      (𝓝 (∫ s in Ioi 0, q s • g s)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => |q s| * B)
      (hm.mono fun _ hn => hq.aestronglyMeasurable.smul hn) ?_ (hq.abs.mul_const B) ?_
    · filter_upwards [hb] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hn s hs) (abs_nonneg _)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact tendsto_const_nhds.smul (hf s hs)
  have hu := he.add hi
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [hp,hm,hb] with n hn hn' hB
  have hd : IntegrableOn (d n) (Ioi 0) := item _ (hn.sub hq) hn' hB
  rw [← integral_add hd (item q hq hn' hB)]
  simp only [d,sub_smul,sub_add_cancel]

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r : ℕ → ℝ → ℝ}

private theorem phase_pos {s : ℝ} (hs : 0 < s) : 0 < 2*phaseMean s := by
  have hw : 0 < weight s := lt_min zero_lt_one (by positivity)
  have := bandWeight_pos
  exact mul_pos (by norm_num) (lt_of_lt_of_le (by positivity) (phase_lower hs.le))

/-- The factor speed/t includes the Jacobian on the far side of the
switch. The test may depend on the sequence as well as on s. -/
theorem Sharp.test (h : Sharp e t u r) {B : ℝ} (hB : 0 ≤ B)
    {f : ℕ → ℝ → E} {g : ℝ → E}
    (hm : ∀ᶠ n in atTop, AEStronglyMeasurable (f n) (volume.restrict (Ioi (u n))))
    (hb : ∀ᶠ n in atTop, ∀ s > u n, ‖f n s‖ ≤ B * weight s)
    (hf : ∀ s > 0, Tendsto (fun n => f n s) atTop (𝓝 (g s))) :
    Tendsto (fun n => ∫ s in Ioi (u n), (speed (e n) (t n) (r n) s / t n) • f n s)
      atTop (𝓝 (∫ s in Ioi 0, (W s / AStar) • g s)) := by
  let G (n : ℕ) (s : ℝ) := (2*phaseMean s)⁻¹ • (Ioi (u n)).indicator (f n) s
  let H (s : ℝ) := (2*phaseMean s)⁻¹ • g s
  let C := 9*B/bandWeight
  have hbw := bandWeight_pos
  have hG : ∀ᶠ n in atTop, AEStronglyMeasurable (G n) (volume.restrict (Ioi 0)) := by
    filter_upwards [hm] with n hn
    have hh := (aestronglyMeasurable_indicator_iff measurableSet_Ioi).mpr hn
    exact (phase_kernel.measurable.const_mul 2).inv.aestronglyMeasurable.smul hh.restrict
  have hC : ∀ᶠ n in atTop, ∀ s > 0, ‖G n s‖ ≤ C := by
    filter_upwards [hb] with n hn
    intro s hs
    have h₀ := phase_pos hs
    unfold G C
    by_cases hx : s ∈ Ioi (u n)
    · rw [indicator_of_mem hx,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h₀),
        inv_mul_le_iff₀ h₀]
      apply (hn s hx).trans
      field_simp
      linarith only [mul_le_mul_of_nonneg_left (phase_lower hs.le) hB]
    rw [indicator_of_notMem hx,smul_zero,norm_zero]
    positivity
  have ht (s : ℝ) (hs : 0 < s) : Tendsto (fun n => G n s) atTop (𝓝 (H s)) := by
    apply (tendsto_const_nhds.smul (hf s hs)).congr'
    filter_upwards [h.start.eventually_lt_const hs] with n hn
    unfold G
    rw [indicator_of_mem (show s ∈ Ioi (u n) from hn)]
  have hw := pair_limit (h.profile.mono fun _ hn => hn.paid_integrable)
    ideal_integrable h.l1 hG hC ht
  have cm (s x : ℝ) (hs : 0 < s) (w : E) :
      (2*phaseMean s*x) • ((2*phaseMean s)⁻¹ • w) = x • w := by
    rw [smul_smul,mul_comm (2*phaseMean s) x,mul_assoc,mul_inv_cancel₀ (phase_pos hs).ne',mul_one]
  have hid : (∫ s in Ioi 0, ideal s • H s) = ∫ s in Ioi 0, (W s/AStar) • g s :=
    setIntegral_congr_fun measurableSet_Ioi (fun s hs => cm s _ hs _)
  rw [hid] at hw
  apply hw.congr'
  filter_upwards [h.profile] with n hn
  let F (s : ℝ) := (speed (e n) (t n) (r n) s / t n) • f n s
  have hq : (∫ s in Ioi 0, (Ioi (u n)).indicator F s) = ∫ s in Ioi (u n), F s := by
    rw [setIntegral_indicator measurableSet_Ioi,inter_eq_right.mpr (Ioi_subset_Ioi hn.start.1.le)]
  apply Eq.trans _ hq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  unfold G paid
  by_cases hx : s ∈ Ioi (u n)
  · simp only [indicator_of_mem hx]
    exact cm s _ hs _
  simp [indicator_of_notMem hx]

end HawkingRadiation.Density
