import HawkingRadiation.ColdBoxRational

/-! Poisson upper bound for the Gaussian loss of one comparison segment. -/
noncomputable section
namespace HawkingRadiation.Uniform.ColdBox
open Warm Real MeasureTheory Set Filter
open scoped Topology

def valid (l : Poles) := ∀ p ∈ l, 0 < p.1

theorem poles_valid : valid poles := by
  unfold valid
  simp [poles]

def bill (s : ℝ) (F : ℝ → ℂ) := π * charge (fun σ => s*σ * log ‖F (s*σ)‖)

private lemma signed_integral {s : ℝ} (hs' : 0 < s) {A : ℂ → ℂ} (h : BoundedAmplitude A)
    {l : Poles} (hl : valid l) :
    IntegrableOn (fun k => linear (fun σ => poissonLoss (s*σ) (probability A) k) l) (Ioi 0) ∧
    (∫ k in Ioi 0, linear (fun σ => poissonLoss (s*σ) (probability A) k) l) =
      π * linear (fun σ => s*σ * log ‖A (Complex.I*(s*σ:ℝ))‖) l := by
  induction l with
  | nil => simp [linear]
  | cons p l ih =>
    obtain ⟨σ,q⟩ := p
    have hs : 0 < (σ:ℝ) := by exact_mod_cast (show 0 < σ from hl _ List.mem_cons_self)
    obtain ⟨hi,he⟩ := h.poisson (mul_pos hs' hs) (G := probability A) (fun _ _ => rfl)
    obtain ⟨ht,hu⟩ := ih (fun p hp => hl p (List.mem_cons_of_mem _ hp))
    simp only [linear]
    refine ⟨(hi.const_mul _).add ht,?_⟩
    rw [integral_add (hi.const_mul _) ht,integral_const_mul,he,hu]
    ring

private lemma signed_identity (f : ℝ → ℝ) (c : ℝ) (p : Poles) :
    linear (fun σ => f σ*c) p = linear f p*c := by
  induction p with
  | nil => simp [linear]
  | cons u p ih =>
    rcases u with ⟨_,_⟩
    rw [linear,linear,ih]
    ring

theorem cost_bound {s : ℝ} (hs : 0 < s) {A : ℂ → ℂ} (h : BoundedAmplitude A) :
    cost (7.5*s) (probability A) ≤ bill s (fun σ => A (Complex.I*σ)) := by
  obtain ⟨hi,he⟩ := signed_integral hs h poles_valid
  unfold cost bill charge
  rw [← integral_neg,mul_div_assoc',← he,← integral_div]
  refine integral_mono (h.log_integrable (by positivity)).neg (hi.div_const _) ?_
  intro k
  have hp := h.probability_range k
  simp only [poissonLoss]
  rw [signed_identity (fun σ => (s*σ)^2/((s*σ)^2+k^2)),mul_div_right_comm,← mul_neg]
  exact mul_le_mul_of_nonneg_right (majorant hs k) (neg_nonneg.mpr (log_nonpos hp.1.le hp.2))

private lemma tendsto_linear {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ}
    (h : ∀ σ > 0, Tendsto (fun n => F n σ) atTop (𝓝 (f σ))) {l : Poles} (hl : valid l) :
    Tendsto (fun n => linear (F n) l) atTop (𝓝 (linear f l)) := by
  induction l with
  | nil => simpa only [linear] using (tendsto_const_nhds (x := (0:ℝ)) (f := atTop (α := ℕ)))
  | cons p l ih =>
    obtain ⟨σ,q⟩ := p
    have hs : 0 < (σ:ℝ) := by exact_mod_cast (show 0 < σ from hl _ List.mem_cons_self)
    simp only [linear]
    exact ((h _ hs).const_mul _).add (ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu)))

theorem tendsto_bill {s : ℝ} (hs' : 0 < s) {F : ℕ → ℝ → ℂ} {f : ℝ → ℂ}
    (h : ∀ σ > 0, Tendsto (fun n => F n σ) atTop (𝓝 (f σ)))
    (hf : ∀ σ > 0, 1 ≤ ‖f σ‖) :
    Tendsto (fun n => bill s (F n)) atTop (𝓝 (bill s f)) :=
  ((tendsto_linear (fun σ hs => ((h _ (mul_pos hs' hs)).norm.log
    (zero_lt_one.trans_le (hf _ (mul_pos hs' hs))).ne').const_mul (s*σ)) poles_valid).div_const _).const_mul _

end HawkingRadiation.Uniform.ColdBox
