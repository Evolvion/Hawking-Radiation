import HawkingRadiation.HeatResolvent
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Recovering the heat order from a Laplace order

A positive mixed-difference transform integrates every power of the
localized test exp(-ht)(1-exp(-ht)) against exp(-t) times the heat
difference. Its unique maximum can be placed at any positive time.
Bernoulli's inequality turns a negative neighborhood into an affine
contradiction. No uniqueness theorem or representing measure is needed.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

def laplace (f : ℝ → ℝ) (x : ℝ) := ∫ t in Ioi 0, exp (-(x*t)) * f t

def Transformable (f : ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → IntegrableOn (fun t => exp (-(x*t)) * f t) (Ioi 0)

variable {f g : ℝ → ℝ} {a c x : ℝ}

private theorem moment (hi : Transformable f) (h : Step) (n : ℕ) (hx : 0 < x) :
    IntegrableOn (fun t => (1-exp (-(h.val*t)))^n * (exp (-(x*t))*f t)) (Ioi 0) ∧
    (∫ t in Ioi 0, (1-exp (-(h.val*t)))^n * (exp (-(x*t))*f t)) =
      delta (List.replicate n h) (laplace f) x := by
  induction n generalizing x with
  | zero => simpa [delta,laplace] using hi x hx
  | succ n ih =>
    obtain ⟨h₁,e₁⟩ := ih hx
    obtain ⟨h₂,e₂⟩ := ih (add_pos hx h.property)
    have he (t : ℝ) : (1-exp (-(h.val*t)))^(n+1) * (exp (-(x*t))*f t) =
        (1-exp (-(h.val*t)))^n * (exp (-(x*t))*f t) -
        (1-exp (-(h.val*t)))^n * (exp (-((x+h.val)*t))*f t) := by
      rw [add_mul,neg_add,exp_add,pow_succ]
      ring
    simp_rw [he]
    refine ⟨h₁.integrable.sub h₂.integrable,?_⟩
    rw [integral_sub h₁ h₂,e₁,e₂,List.replicate_succ,delta_cons]

private def peak (h c t : ℝ) := exp (-(h*t))*(1-exp (-(h*t))) / c

private theorem peak_moment (hi : Transformable f) (hm : CM (laplace f))
    (h : Step) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun t => (peak h.val c t)^n * (exp (-t) * f t)) (Ioi 0) ∧
    0 ≤ ∫ t in Ioi 0, (peak h.val c t)^n * (exp (-t) * f t) := by
  have hx : 0 < 1+(n:ℝ)*h.val := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (by positivity) h.property.le)
  obtain ⟨h₁,e₁⟩ := moment hi h n hx
  have he (t : ℝ) : (peak h.val c t)^n * (exp (-t)*f t) =
      (c^n)⁻¹ * ((1-exp (-(h.val*t)))^n * (exp (-((1+(n:ℝ)*h.val)*t))*f t)) := by
    rw [show -((1+(n:ℝ)*h.val)*t) = -t + (n:ℝ)*(-(h.val*t)) by ring,
      exp_add,exp_nat_mul,peak,div_pow,mul_pow]
    ring
  simp_rw [he]
  refine ⟨h₁.integrable.const_mul _,?_⟩
  rw [integral_const_mul,e₁]
  exact mul_nonneg (by positivity) (hm _ _ hx)

private theorem localize {y : ℝ} (hy : 0 < y) (hf : ContinuousAt f y) (hn : f y < 0) :
    ∃ (h : Step) (c : ℝ), 0 < c ∧ 1 < peak h.val c y ∧
      ∀ t, 1 < peak h.val c t → f t < 0 := by
  let h : Step := ⟨log 2/y, div_pos (log_pos (by norm_num)) hy⟩
  have he : exp (-(h.val*y)) = 1/2 := by
    simp only [h, div_mul_cancel₀ _ hy.ne',exp_neg,exp_log (by norm_num : (0:ℝ) < 2),one_div]
  let inv := fun u => -(log u)/h.val
  have hi (t : ℝ) : inv (exp (-(h.val*t))) = t := by
    unfold inv
    rw [log_exp,neg_neg,mul_div_cancel_left₀ _ h.property.ne']
  have hu : inv (1/2) = y := by rw [← he,hi]
  have hc : ContinuousAt inv (1/2) :=
    (continuousAt_log (by norm_num : (1:ℝ)/2 ≠ 0)).neg.div_const _
  have hs : Tendsto (fun u => f (inv u)) (𝓝 (1/2)) (𝓝 (f y)) :=
    hf.tendsto.comp (show Tendsto inv (𝓝 (1/2)) (𝓝 y) by simpa only [hu] using hc.tendsto)
  obtain ⟨ε,hε,hδ⟩ := Metric.eventually_nhds_iff.mp (hs.eventually_lt_const hn)
  let c := max (1/8:ℝ) (1/4-ε^2)
  have hc₀ : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hc₁ : c < 1/4 := max_lt (by norm_num) (by linarith [sq_pos_of_pos hε])
  refine ⟨h,c,hc₀,?_,?_⟩
  · rw [peak,he,one_lt_div hc₀]
    linarith
  intro t ht
  rw [peak,one_lt_div hc₀] at ht
  have hw : dist (exp (-(h.val*t))) (1/2) < ε := by
    rw [Real.dist_eq]
    exact abs_lt_of_sq_lt_sq (by linarith only [ht,
      show 1/4-ε^2 ≤ c from le_max_right _ _]) hε.le
  simpa only [hi] using hδ hw

private theorem bernoulli_test {p u : ℝ} (hp : 0 ≤ p) (hu : 1 < p → u < 0) (n : ℕ) :
    p^n * u + n * (max (p-1) 0 * |u|) ≤ |u| := by
  rcases le_or_gt p 1 with h|h
  · rw [max_eq_right (sub_nonpos.mpr h),zero_mul,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (le_abs_self u) (pow_nonneg hp n)).trans
      (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hp h))
  · have hn := hu h
    have hh := one_add_mul_le_pow (show -2 ≤ p-1 by linarith) n
    rw [add_sub_cancel] at hh
    rw [max_eq_left (sub_nonneg.mpr h.le),abs_of_neg hn]
    linarith only [mul_le_mul_of_nonpos_right hh hn.le,hn]

theorem laplace_nonneg (hi : Transformable f) (hm : CM (laplace f))
    (hf : ContinuousOn f (Ioi 0)) {y : ℝ} (hy : 0 < y) : 0 ≤ f y := by
  by_contra! hn
  have hc := hf.continuousAt (Ioi_mem_nhds hy)
  obtain ⟨h,c,hc₀,hmx,hs⟩ := localize hy hc hn
  let G := fun t => exp (-t) * f t
  let p := peak h.val c
  let L := fun t => max (p t - 1) 0 * |G t|
  have hG : IntegrableOn G (Ioi 0) := by simpa [G] using hi 1 zero_lt_one
  have hP : Continuous p := by unfold p peak; fun_prop
  have hp (t : ℝ) (ht : 0 < t) : p t ∈ Icc 0 (1/c) := by
    have hu := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos h.property ht).le)
    exact ⟨div_nonneg (mul_nonneg (exp_pos _).le (sub_nonneg.mpr hu)) hc₀.le,
      div_le_div_of_nonneg_right (by nlinarith [exp_pos (-(h.val*t))]) hc₀.le⟩
  have hL : IntegrableOn L (Ioi 0) := by
    apply hG.integrable.abs.bdd_mul (c := 1/c)
      (Measurable.aestronglyMeasurable (by fun_prop))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [(hp t ht).2]) (by positivity)
  have hLp : 0 < ∫ t in Ioi 0, L t := by
    have h₀ : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] L :=
      Eventually.of_forall fun _ => mul_nonneg (le_max_right _ _) (abs_nonneg _)
    apply (setIntegral_pos_iff_support_of_nonneg_ae h₀ hL).mpr
    have h₁ : ContinuousAt L y := by unfold L G; fun_prop
    have h₂ : L y ≠ 0 :=
      (mul_pos (lt_max_of_lt_left (show 0 < p y - 1 from sub_pos.mpr hmx))
        (abs_pos.mpr (mul_ne_zero (exp_ne_zero _) hn.ne))).ne'
    exact volume.measure_pos_of_mem_nhds (inter_mem (h₁.eventually_ne h₂) (Ioi_mem_nhds hy))
  obtain ⟨n,hn'⟩ := exists_nat_gt ((∫ t in Ioi 0, |G t|)/(∫ t in Ioi 0, L t))
  rw [div_lt_iff₀ hLp] at hn'
  obtain ⟨hI,hN⟩ := peak_moment hi hm h hc₀ n
  have hJ := hL.integrable.const_mul (n:ℝ)
  have hK : (∫ t in Ioi 0, p t ^ n * G t + n * L t) ≤ ∫ t in Ioi 0, |G t| := by
    apply integral_mono_ae (hI.integrable.add hJ) hG.integrable.abs
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact bernoulli_test (u := G t) (hp t ht).1
      (fun h => mul_neg_of_pos_of_neg (exp_pos _) (hs t h)) n
  change IntegrableOn (fun t => p t ^ n * G t) (Ioi 0) at hI
  change 0 ≤ ∫ t in Ioi 0, p t ^ n * G t at hN
  rw [integral_add hI.integrable hJ, integral_const_mul] at hK
  linarith only [hn',hK,hN]

theorem heat_order (hi : Transformable f) (hj : Transformable g)
    (hf : ContinuousOn f (Ioi 0)) (hg : ContinuousOn g (Ioi 0))
    (hm : CM (fun x => laplace g x - laplace f x)) (hx : 0 < x) :
    f x ≤ g x := by
  have ht : Transformable (fun t => g t - f t) := by
    intro y hy
    simp_rw [mul_sub]
    exact (hj y hy).integrable.sub (hi y hy).integrable
  have hu : CM (laplace (fun t => g t - f t)) := by
    intro l y hy
    rw [delta_congr (g := fun z => laplace g z - laplace f z) l hy (by
      intro z hz
      simp only [laplace,mul_sub]
      exact integral_sub (hj z hz) (hi z hz))]
    exact hm l y hy
  exact sub_nonneg.mp (laplace_nonneg ht hu (hg.sub hf) hx)

end HawkingRadiation.Heat
