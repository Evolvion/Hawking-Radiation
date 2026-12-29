import HawkingRadiation.AngularGreenFlux
import HawkingRadiation.HotPoisson

/-!
# An integrated local angular bound independent of both endpoints

Use the positive-real regularization z/(1+δz) a distance δ above the
axis. Removing it by Fatou requires neither a threshold estimate nor any
control of resonances on the real axis.
-/
noncomputable section
namespace HawkingRadiation.Angular.Green
open Set Filter Complex MeasureTheory HawkingRadiation.Uniform
open scoped Topology ComplexConjugate

/-- A positive integrable function with a controlled integral. -/
structure Budget (f : ℝ → ℝ) (C : ℝ) : Prop where
  pos : ∀ k, 0 < k → 0 ≤ f k
  int : IntegrableOn f (Ioi 0)
  bound : (∫ k in Ioi 0, f k) ≤ C

variable {f g : ℝ → ℝ} {C D : ℝ}

lemma Budget.add (hf : Budget f C) (hg : Budget g D) :
    Budget (fun k => f k + g k) (C+D) where
  pos k hk := add_nonneg (hf.pos k hk) (hg.pos k hk)
  int := hf.int.add hg.int
  bound := by rw [integral_add hf.int hg.int]; exact add_le_add hf.bound hg.bound

lemma Budget.mono (hf : Budget f C) (hm : Measurable g)
    (h : ∀ k, 0 < k → 0 ≤ g k ∧ g k ≤ f k) : Budget g C := by
  have hh : ∀ᵐ k ∂volume.restrict (Ioi 0), 0 ≤ g k ∧ g k ≤ f k := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using h k hk
  have hi : IntegrableOn g (Ioi 0) := by
    refine hf.int.mono' hm.aestronglyMeasurable ?_
    filter_upwards [hh] with k hk
    rw [Real.norm_of_nonneg hk.1]; exact hk.2
  exact ⟨fun k hk => (h k hk).1,hi,(integral_mono_ae hi hf.int
    (hh.mono fun _ hk => hk.2)).trans hf.bound⟩

lemma Budget.fatou {F : ℕ → ℝ → ℝ} (hC : 0 ≤ C) (h : ∀ n, Budget (F n) C)
    (ht : ∀ k, 0 < k → Tendsto (fun n => F n k) atTop (𝓝 (f k))) : Budget f C := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  have htend : ∀ᵐ k ∂μ, Tendsto (fun n => F n k) atTop (𝓝 (f k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using ht k hk
  have hfat : liminf (fun n => ∫⁻ k, ‖F n k‖ₑ ∂μ) atTop ≤ ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    refine .of_forall fun n => ?_
    rw [← ofReal_integral_norm_eq_lintegral_enorm (h n).int]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq (integral_congr_ae ?_)) (h n).bound)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact Real.norm_of_nonneg ((h n).pos k hk)
  have hf : Integrable f μ := integrable_of_tendsto htend (fun n => (h n).int.1)
    ((lt_of_le_of_lt hfat ENNReal.ofReal_lt_top).ne)
  refine ⟨fun k hk => ge_of_tendsto (ht k hk) (.of_forall fun n => (h n).pos k hk),hf, ?_⟩
  have hnorm := (lintegral_enorm_le_liminf_of_tendsto htend
    (fun n => (h n).int.1.aemeasurable.enorm)).trans hfat
  refine (integral_mono hf hf.norm (fun k => le_abs_self _)).trans ?_
  rw [integral_norm_eq_lintegral_enorm hf.1]
  exact ENNReal.toReal_le_of_le_ofReal hC hnorm

private def clip (δ : ℝ) (z : ℂ) := z / (1+δ*z)

variable {e : Exterior} {Λ a b r δ : ℝ} {k z : ℂ}

private lemma clip_pos (hd : 0 < δ) (hz : 0 ≤ z.re) : 0 ≤ (clip δ z).re := by
  rw [clip,div_re,← add_div]
  refine div_nonneg ?_ (normSq_nonneg _)
  simp only [add_re,add_im,one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im]
  nlinarith [mul_nonneg hd.le (sq_nonneg z.im),mul_nonneg hd.le (sq_nonneg z.re)]

private lemma one_re (hd : 0 < δ) (hz : 0 ≤ z.re) : 1 ≤ ‖1+(δ:ℂ)*z‖ := by
  refine le_trans ?_ (re_le_norm _)
  simpa using mul_nonneg hd.le hz

private lemma clip_bound (hd : 0 < δ) (hz : 0 ≤ z.re) : ‖clip δ z‖ ≤ 1/δ := by
  rw [clip,norm_div,div_le_div_iff₀ (lt_of_lt_of_le zero_lt_one (one_re hd hz)) hd,one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,← normSq_eq_norm_sq,← normSq_eq_norm_sq]
  simp only [normSq_apply,add_re,add_im,Complex.one_re,one_im,mul_re,mul_im,ofReal_re,ofReal_im]
  nlinarith

private def shift (e : Exterior) (Λ a b r δ : ℝ) (k : ℂ) :=
  clip δ (Z e Λ a b r (k + I*δ))

private lemma shift_im (hd : 0 < δ) (hk : 0 ≤ k.im) : 0 < (k + I*δ).im := by
  simpa using add_pos_of_nonneg_of_pos hk hd

private lemma shift_ne (hd : 0 < δ) (hk : 0 ≤ k.im) : k + I*δ ≠ 0 :=
  fun he => (shift_im hd hk).ne (by simp [he])

namespace Segment
variable (h : Segment e Λ a b)
include h

private lemma amplitude (hd : 0 < δ) (hr : r ∈ Icc a b) :
    BoundedAmplitude (fun k => Complex.exp (shift e Λ a b r δ k)) where
  analytic k hk := by
    have hz := h.re_nonneg (shift_im hd hk).le (shift_ne hd hk) hr
    have ha := (h.analyticZ (shift_im hd hk).le (shift_ne hd hk) hr).comp (f := fun z => z+I*δ) (x := k)
      (analyticAt_id.add analyticAt_const)
    exact (ha.div (analyticAt_const.add (analyticAt_const.mul ha))
      (norm_pos_iff.mp (zero_lt_one.trans_le (one_re hd hz)))).cexp
  lower k hk := by
    rw [norm_exp]
    exact Real.one_le_exp_iff.mpr (clip_pos hd
      (h.re_nonneg (shift_im hd hk).le (shift_ne hd hk) hr))
  upper := by
    refine ⟨Real.exp (1/δ),fun k hk => ?_⟩
    rw [norm_exp,Real.exp_le_exp]
    exact (re_le_norm _).trans (clip_bound hd
      (h.re_nonneg (shift_im hd hk).le (shift_ne hd hk) hr))
  even x := by
    have he := h.mirrorZ (x + I*δ) hr
    rw [map_add,conj_ofReal,map_mul,conj_I,conj_ofReal,neg_mul,neg_add,neg_neg] at he
    rw [norm_exp,norm_exp,shift,shift,ofReal_neg,he]
    simp [clip,div_re,normSq_apply]

private lemma regular (hd : 0 < δ) (hr : r ∈ Icc a b) :
    Budget (fun k : ℝ => (shift e Λ a b r δ k).re / (k^2+1)) (Real.pi/2) := by
  let G (k : ℝ) := 1/‖Complex.exp (shift e Λ a b r δ k)‖^2
  obtain ⟨hi,he⟩ := (h.amplitude hd hr).poisson zero_lt_one (G := G) (fun _ _ => rfl)
  have hn : (fun k : ℝ => (shift e Λ a b r δ k).re / (k^2+1)) =
      (fun k => (1/2)*poissonLoss 1 G k) := by
    funext k
    simp only [G,poissonLoss]
    rw [one_div (‖_‖^2),Real.log_inv,neg_neg,Real.log_pow,norm_exp,Real.log_exp]
    push_cast
    rw [one_pow,add_comm (1:ℝ)]
    ring
  refine ⟨fun k _ => div_nonneg (clip_pos hd (h.re_nonneg
    (shift_im hd (k := k) le_rfl).le (shift_ne hd le_rfl) hr)) (by positivity),?_,?_⟩
  · rw [hn]; exact hi.const_mul _
  rw [hn,integral_const_mul,he,norm_exp,Real.log_exp,ofReal_one,mul_one,mul_one]
  have hb : (shift e Λ a b r δ I).re ≤ 1 := by
    refine (re_le_norm _).trans ?_
    rw [shift,clip,norm_div,div_le_one (zero_lt_one.trans_le (one_re hd
      (h.re_nonneg (shift_im hd (k := I) (by simp)).le (shift_ne hd (by simp)) hr)))]
    refine le_trans ?_ (one_re hd
      (h.re_nonneg (shift_im hd (k := I) (by simp)).le (shift_ne hd (by simp)) hr))
    rw [show I+I*δ=I*((1+δ:ℝ):ℂ) by push_cast; ring]
    exact h.imag_le (by positivity) hr
  nlinarith [Real.pi_pos]

lemma poisson (hr : r ∈ Icc a b) :
    Budget (fun k : ℝ => (Z e Λ a b r k).re/(k^2+1)) (Real.pi/2) := by
  refine Budget.fatou (by positivity) (fun n => h.regular
    (δ := 1/(n+1:ℝ)) (by positivity) hr) ?_
  intro w hw
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hh := ht.ofReal
  rw [ofReal_zero] at hh
  have hk := (tendsto_const_nhds (x := (w:ℂ))).add (hh.const_mul I)
  rw [mul_zero,add_zero] at hk
  have hz := (h.analyticZ (k := w) le_rfl (ofReal_ne_zero.mpr hw.ne') hr).continuousAt.tendsto.comp hk
  have he := hz.div ((hh.mul hz).const_add 1) (by simp)
  rw [zero_mul,add_zero,div_one] at he
  exact (continuous_re.continuousAt.tendsto.comp he).div_const _

end Segment
end HawkingRadiation.Angular.Green
