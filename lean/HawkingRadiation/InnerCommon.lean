import HawkingRadiation.InnerSeries
import HawkingRadiation.InnerQuadratic

/-! # Cancellation of the entire quadratic inner correction

The limit is a single explicit real integral depending only on the
chosen wall and its harmonic offset. The optical displacement in this
coefficient is universal, even for nonsmooth minimizing sequences.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density HawkingRadiation.Uniform

def common (ρ π₀ : ℝ) :=
  ∫ k in Ioi 0, waveCoeff ρ π₀ k * HawkingRadiation.weight k

section
variable {e : ℕ → Exterior} {t D N u δ : ℕ → ℝ} {r : ℕ → ℝ → ℝ} {k ρ π₀ q : ℝ}

private theorem eventual_power (h : Sharp e t u r)
    (hd : Tendsto δ atTop (𝓝 0))
    (hf : Tendsto (fun n => (t n+δ n)*first (u n) (speed (e n) (t n) (r n))/t n)
      atTop (𝓝 0))
    (hn : Tendsto (fun n => (N n-1)/t n) atTop (𝓝 (π*muStar*k)))
    (hs : ∀ᶠ n in atTop, ∃ (M : ℂ) (p : Projected (e n) (t n) k ρ (D n) (N n) M),
      Ready p (u n) π₀ q (δ n) (r n)) :
    Tendsto (fun n => powerError (e n) (t n) (u n) ρ π₀ k (D n) (N n) (r n)/(t n)^2)
      atTop (𝓝 (waveCoeff ρ π₀ k)) := by
  obtain ⟨j,hj⟩ := eventually_atTop.mp hs
  let φ := fun n : ℕ => n+j
  have hh : Tendsto φ atTop atTop := tendsto_add_atTop_nat j
  have hc : Sharp (e ∘ φ) (t ∘ φ) (u ∘ φ) (r ∘ φ) :=
    ⟨h.limit.subseq hh,hh.eventually h.profile,h.start.comp hh,h.initial.comp hh,
      fun y hy => hh.eventually (h.ceiling y hy)⟩
  choose M p hp using fun n => hj (φ n) (Nat.le_add_left _ _)
  have he : AtFrequency (e := e ∘ φ) (t := t ∘ φ) (D := D ∘ φ) (N := N ∘ φ)
      (M := M) (k := k) (ρ := ρ) p (u ∘ φ) (r ∘ φ) π₀ q (δ ∘ φ) :=
    ⟨hc,hp,hd.comp hh,hf.comp hh,hn.comp hh⟩
  exact (tendsto_add_atTop_iff_nat j).mp he.power_limit

end

variable {e f : ℕ → Exterior} {t T : ℕ → ℝ} {N : ℕ → ℝ → ℝ} {ρ π₀ B : ℝ}

namespace WallData

variable (d : WallData e t N ρ π₀)

theorem shift_limit (c : CoreLimit f t) :
    Tendsto (fun n => d.δ n/d.C) atTop (𝓝 0) := by
  have hh : Tendsto d.δ atTop (𝓝 0) := by
    apply tendsto_const_nhds.squeeze' d.rate d.nonneg
    filter_upwards [d.nonneg,c.log_one] with n hn hm
    exact le_mul_of_one_le_right hn hm
  simpa only [zero_div] using hh.div_const d.C

theorem price_limit (c : CoreLimit f t)
    (hn : ∀ᶠ n in atTop, 0 ≤ momentSeq e t ρ π₀ n)
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, momentSeq e t ρ π₀ n ≤ K*t n*scaleLog (t n)) :
    Tendsto (fun n => (t n+d.δ n/d.C)*momentSeq e t ρ π₀ n/t n) atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := hl
  have hh := ((c.log_small 1).add (d.rate.div_const d.C)).const_mul K
  rw [zero_div,add_zero,mul_zero] at hh
  have hp := zero_lt_one.trans_le d.Cpos
  apply tendsto_const_nhds.squeeze' hh
  · filter_upwards [hn,d.nonneg] with n h hn'
    have ht := scale_pos c.scale n
    exact div_nonneg (mul_nonneg (by positivity) h) ht.le
  filter_upwards [hk,d.nonneg] with n h hn'
  have ht := scale_pos c.scale n
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ t n+d.δ n/d.C)) ht.le).trans_eq
  field_simp

theorem spectral_limit (c : CoreLimit f t)
    (hs : Sharp e T (startSeq ρ π₀ e t) (paths ρ π₀ e t))
    (hT : T =ᶠ[atTop] t)
    (hd : ∀ᶠ n in atTop, Sample (e n) (t n) ρ π₀ d.b d.C (d.δ n) B (N n) False)
    (hp : Tendsto (fun n => (t n+d.δ n/d.C)*momentSeq e t ρ π₀ n/t n) atTop (𝓝 0))
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => afterPole (e n) (t n) ρ π₀ d.b (N n) k/(t n)^2)
      atTop (𝓝 (waveCoeff ρ π₀ k * HawkingRadiation.weight k)) := by
  have hh : ∀ᶠ n in atTop, k ∈ band d.b (t n) := by
    have hu := c.cold.sqrt.const_mul d.b
    rw [sqrt_zero,mul_zero] at hu
    filter_upwards [hu.eventually_lt_const hk,c.log_large.eventually (eventually_ge_atTop k)]
      with n hn hm
    exact ⟨hn.le,by linarith only [hk,hm]⟩
  let D := fun n => exteriorSpectrum (e n) k
  have hv := eventual_power (D := D) (N := fun n => N n k) (k := k) (ρ := ρ)
    (π₀ := π₀) (q := cap B k) hs (d.shift_limit c)
    (hp.congr' (by filter_upwards [hT] with n hn; rw [hn]; rfl))
    ((d.compact k hk).congr' (by filter_upwards [hT] with n hn; rw [hn])) (by
      filter_upwards [hd,hh,hT] with n hn hb ht
      rw [ht]
      obtain ⟨M,p,ha,_⟩ := hn.on_band hb
      exact ⟨M,p,ha⟩)
  apply (hv.mul_const (HawkingRadiation.weight k)).congr'
  filter_upwards [hh,hT] with n hb ht
  rw [ht,Sample.decomposition hb,div_mul_eq_mul_div]
  rfl

include d in
theorem common_limit (c : CoreLimit f t) (h : Base e t ρ) (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hs : Sharp e T (startSeq ρ π₀ e t) (paths ρ π₀ e t)) (hT : T =ᶠ[atTop] t)
    (hl : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop, momentSeq e t ρ π₀ n ≤ K*t n*scaleLog (t n)) :
    Tendsto (fun n => errorSeq e t ρ π₀ N n/(t n)^2) atTop (𝓝 (common ρ π₀)) := by
  obtain ⟨B,hB,hd⟩ := (d.control c).samples c h hρ hπ
  change ∀ᶠ n in atTop, Sample (e n) (t n) ρ π₀ d.b d.C (d.δ n) B (N n) False at hd
  have hp := d.price_limit c (hd.mono fun _ hn => hn.linear_nonneg) hl
  have hi : Tendsto (fun n => ∫ k in Ioi 0, afterPole (e n) (t n) ρ π₀ d.b (N n) k/(t n)^2)
      atTop (𝓝 (common ρ π₀)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun k => envelope B k*2)
      (hd.mono (fun _ hn => (hn.identity.1.div_const _).aestronglyMeasurable)) ?_
      ((envelope_integrable B).mul_const 2) ?_
    · filter_upwards [hd,hp.eventually_lt_const zero_lt_one] with n hn hb
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have ht := hn.core.pos
      rw [div_lt_iff₀ ht,one_mul] at hb
      rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (t n)),div_le_iff₀ (by positivity)]
      apply (hn.bound_error hk).trans
      rw [mul_assoc (envelope B k) 2]
      apply mul_le_mul_of_nonneg_left _ (envelope_pos hn.pos hk).le
      change _ + t n * (t n+d.δ n/d.C) * momentSeq e t ρ π₀ n ≤ _
      linarith only [mul_le_mul_of_nonneg_left hb.le ht.le]
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact d.spectral_limit c hs hT hd hp hk
  have hv := hi.add ((d.control c).low_limit hd)
  rw [add_zero] at hv
  apply hv.congr'
  filter_upwards [hd] with n hn
  rw [integral_div,hn.identity.2]
  change (_ - _)/_ + paidPole (e n) (t n) d.b (N n)/_ =
    discrepancy (e n) (t n) ρ π₀ (N n)/_
  rw [sub_div,sub_add_cancel]

end WallData

end HawkingRadiation.Inner
