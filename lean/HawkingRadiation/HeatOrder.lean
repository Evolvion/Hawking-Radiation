import HawkingRadiation.RetainedLoss
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Multipliers preserving Gaussian integral order

Work with the signed difference of the two damped spectra. A bounded
multiplier preserving positivity at every positive damping can be used
repeatedly. This property passes to pointwise limits and gives a direct
proof of the required comparison without a representation theorem.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

def Positive (f : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, 0 < u →
    IntegrableOn (fun k => f k * exp (-u*k^2)) (Ioi 0) ∧
    0 ≤ ∫ k in Ioi 0, f k * exp (-u*k^2)

structure Multiplier (m : ℝ → ℝ) : Prop where
  bound : ∀ k : ℝ, 0 < k → m k ∈ Icc 0 1
  preserve : ∀ {f : ℝ → ℝ}, Positive f → Positive (fun k => f k * m k)

variable {f g m p : ℝ → ℝ} {a b c u : ℝ}

theorem Positive.mix (hf : Positive f) (hg : Positive g) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Positive (fun k => a * f k + b * g k) := by
  intro u hu
  obtain ⟨hf',h₁⟩ := hf u hu
  obtain ⟨hg',h₂⟩ := hg u hu
  have hi := hf'.integrable.const_mul a
  have hj := hg'.integrable.const_mul b
  simp_rw [add_mul, mul_assoc]
  refine ⟨hi.add hj, ?_⟩
  rw [integral_add hi hj, integral_const_mul, integral_const_mul]
  exact add_nonneg (mul_nonneg ha h₁) (mul_nonneg hb h₂)

theorem Multiplier.one : Multiplier (fun _ => 1) :=
  ⟨fun _ _ => ⟨zero_le_one,le_rfl⟩,fun hf => by simpa using hf⟩

theorem Multiplier.mul (hm : Multiplier m) (hp : Multiplier p) :
    Multiplier (fun k => m k * p k) where
  bound k hk := ⟨mul_nonneg (hm.bound k hk).1 (hp.bound k hk).1,
    (mul_le_of_le_one_right (hm.bound k hk).1 (hp.bound k hk).2).trans (hm.bound k hk).2⟩
  preserve hf := by simpa only [mul_assoc] using hp.preserve (hm.preserve hf)

theorem Multiplier.prod {m : ℕ → ℝ → ℝ} (hm : ∀ n, Multiplier (m n)) (N : ℕ) :
    Multiplier (fun k => ∏ n ∈ Finset.range N, m n k) := by
  induction N with
  | zero => simpa using Multiplier.one
  | succ N ih => simpa only [Finset.prod_range_succ] using ih.mul (hm N)

/-- Bounded pointwise closure, on the open positive half-line only. -/
theorem Multiplier.limit {M : ℕ → ℝ → ℝ} (hm : ∀ n, Multiplier (M n))
    (ht : ∀ k : ℝ, 0 < k → Tendsto (fun n => M n k) atTop (𝓝 (m k))) :
    Multiplier m where
  bound k hk := isClosed_Icc.mem_of_tendsto (ht k hk)
    (Eventually.of_forall fun n => (hm n).bound k hk)
  preserve := by
    intro f hf u hu
    let W := fun k => f k * exp (-u*k^2)
    let F := fun n k => f k * M n k * exp (-u*k^2)
    let G := fun k => f k * m k * exp (-u*k^2)
    have hW : IntegrableOn W (Ioi 0) := (hf u hu).1
    have hF (n : ℕ) : AEStronglyMeasurable (F n) (volume.restrict (Ioi 0)) :=
      ((hm n).preserve hf u hu).1.integrable.aestronglyMeasurable
    have hG : ∀ᵐ k ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n => F n k) atTop (𝓝 (G k)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact ((ht k hk).const_mul (f k)).mul_const _
    have hbound (q : ℝ) (k : ℝ) (hq : q ∈ Icc (0:ℝ) 1) :
        ‖f k * q * exp (-u*k^2)‖ ≤ ‖W k‖ := by
      rw [mul_right_comm, norm_mul, norm_of_nonneg hq.1]
      exact mul_le_of_le_one_right (norm_nonneg _) hq.2
    have hFn (n : ℕ) : ∀ᵐ k ∂volume.restrict (Ioi (0:ℝ)), ‖F n k‖ ≤ ‖W k‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact hbound _ _ ((hm n).bound k hk)
    constructor
    · apply hW.integrable.mono (aestronglyMeasurable_of_tendsto_ae atTop hF hG)
      filter_upwards [ae_all_iff.mpr hFn, hG] with k hk hl
      exact le_of_tendsto hl.norm (Eventually.of_forall hk)
    · apply ge_of_tendsto (tendsto_integral_of_dominated_convergence _
        hF hW.integrable.norm hFn hG)
      exact Eventually.of_forall fun n => ((hm n).preserve hf u hu).2

private def joint (f : ℝ → ℝ) (u c k s : ℝ) :=
  f k * exp (-u*k^2) * exp (-(1+c*k^2)*s)

private theorem joint_integrable (hf : Positive f) (hu : 0 < u) (hc : 0 ≤ c) :
    Integrable (Function.uncurry (joint f u c))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi 0))) := by
  have hi := (hf u hu).1.integrable
  apply (hi.mul_prod (integrableOn_exp_neg_Ioi 0).integrable).mono
  · exact hi.aestronglyMeasurable.comp_fst.mul
      (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)] with z hz
    have hs : 0 < z.2 := hz
    simp only [Function.uncurry, joint, norm_mul, norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith only [mul_nonneg (mul_nonneg hc (sq_nonneg z.1)) hs.le]

private theorem joint_s (f : ℝ → ℝ) (u k : ℝ) (hc : 0 ≤ c) :
    (∫ s in Ioi 0, joint f u c k s) = f k * (1/(1+c*k^2)) * exp (-u*k^2) := by
  have hm : 0 < 1+c*k^2 := by positivity
  unfold joint
  rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hm), mul_zero, exp_zero, neg_div_neg_eq]
  ring

private theorem joint_k (hf : Positive f) (hu : 0 < u) (hc : 0 ≤ c)
    {s : ℝ} (hs : 0 < s) : 0 ≤ ∫ k in Ioi 0, joint f u c k s := by
  have he (k : ℝ) : joint f u c k s = exp (-s) * (f k * exp (-(u+c*s)*k^2)) := by
    unfold joint
    rw [mul_assoc, ← exp_add, mul_left_comm, ← exp_add]
    ring_nf
  simp_rw [he]
  rw [integral_const_mul]
  exact mul_nonneg (exp_pos _).le (hf _ (by positivity)).2

/-- Integrating one extra positive damping against the exponential law. -/
theorem Multiplier.resolvent (hc : 0 ≤ c) :
    Multiplier (fun k => 1/(1+c*k^2)) where
  bound k _ := ⟨by positivity, (div_le_one (by positivity)).mpr
    (le_add_of_nonneg_right (by positivity))⟩
  preserve := by
    intro f hf u hu
    have hi := joint_integrable hf hu hc
    constructor
    · refine hi.integral_prod_left.congr ?_
      exact Eventually.of_forall fun k => joint_s _ _ k hc
    · simp_rw [← joint_s _ _ _ hc]
      rw [integral_integral_swap hi]
      apply integral_nonneg_of_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact joint_k hf hu hc hs

/-- A convex combination of the identity and the resolvent. -/
theorem Multiplier.ratio (hb : 0 ≤ b) (hbc : b ≤ c) :
    Multiplier (fun k => (1+b*k^2)/(1+c*k^2)) := by
  have hc := hb.trans hbc
  rcases hc.eq_or_lt with h|hc'
  · have hb' : b = 0 := by linarith
    simp only [← h,hb',zero_mul,add_zero,div_one]
    exact Multiplier.one
  constructor
  · intro k _
    exact ⟨by positivity, (div_le_one (by positivity)).mpr
      (add_le_add_right (mul_le_mul_of_nonneg_right hbc (sq_nonneg k)) _)⟩
  · intro f hf
    have he (k : ℝ) :
        f k * ((1+b*k^2)/(1+c*k^2)) =
        b/c * f k + (1-b/c) * (f k * (1/(1+c*k^2))) := by
      have hden : 0 < 1+c*k^2 := by positivity
      field_simp
      ring
    simp_rw [he]
    exact hf.mix ((Multiplier.resolvent hc).preserve hf) (by positivity)
      (sub_nonneg.mpr ((div_le_one hc').mpr hbc))

end HawkingRadiation.Heat
