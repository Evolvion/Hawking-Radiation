import HawkingRadiation.HeatMoments

/-! # Weak convergence using only positive-energy data

The two transforms need not converge individually. A uniform mass
bound at a single energy and convergence of their differences suffice.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Trials
open Slab

variable {ι : Type*} {φ : Filter ι} {F G : ι → ℝ → ℝ} {x : ℝ} (l h : Step)

theorem hits_weak (hd : ∀ y, 0 < y → Tendsto (fun i => F i y - G i y) φ (𝓝 0))
    (k : ℕ) (hx : 0 < x) :
    Tendsto (fun i => hits l h k (F i) x - hits l h k (G i) x) φ (𝓝 0) := by
  induction k generalizing F G with
  | zero => exact hd x hx
  | succ k ih =>
    apply ih (F := fun i => win l h (F i)) (G := fun i => win l h (G i))
    intro y hy
    have hu := add_pos hy l.property
    have hh := (hd _ hu).sub (hd _ (add_pos hu h.property))
    rw [sub_self] at hh
    apply hh.congr'
    filter_upwards with i
    unfold win
    ring

private theorem poly_weak (hf : ∀ᶠ i in φ, CM (F i)) (hg : ∀ᶠ i in φ, CM (G i))
    (hd : ∀ y, 0 < y → Tendsto (fun i => F i y - G i y) φ (𝓝 0))
    (p : Polynomial ℝ) (hx : 0 < x) :
    Tendsto (fun i => test l h (fun u => p.eval u) (F i) x -
      test l h (fun u => p.eval u) (G i) x) φ (𝓝 0) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have hu := hp.add hq
    rw [add_zero] at hu
    apply hu.congr'
    filter_upwards [hf,hg] with i hi hj
    have he (H : ℝ → ℝ) (hH : CM H) :
        test l h (fun u => (p+q).eval u) H x = test l h (fun u => p.eval u) H x +
          test l h (fun u => q.eval u) H x := by
      apply Tendsto.limUnder_eq
      apply ((sample_limit l h hH hx p.continuous.continuousOn).add
        (sample_limit l h hH hx q.continuous.continuousOn)).congr'
      filter_upwards with n
      simp only [Polynomial.eval_add,sample]
      exact (tree_add _ _ _ _ _ _ _ _).symm
    rw [he _ hi,he _ hj]
    ring
  | monomial k a =>
    have hu := (hits_weak l h hd k hx).const_mul a
    rw [mul_zero] at hu
    apply hu.congr'
    filter_upwards [hf,hg] with i hi hj
    have he (H : ℝ → ℝ) (hH : CM H) :
        test l h (fun u => (Polynomial.monomial k a).eval u) H x = a*hits l h k H x := by
      apply Tendsto.limUnder_eq
      apply ((moment l h hH hx k).const_mul a).congr'
      filter_upwards with n
      simp only [Polynomial.eval_monomial,sample]
      exact (tree_scale _ _ _ _ _ _ _ _).symm
    rw [he _ hi,he _ hj,mul_sub]

theorem test_weak {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1)) (hx : 0 < x)
    (hf : ∀ᶠ i in φ, CM (F i)) (hg : ∀ᶠ i in φ, CM (G i))
    (hb : ∃ K : ℝ, ∀ᶠ i in φ, G i x ≤ K)
    (hd : ∀ y, 0 < y → Tendsto (fun i => F i y - G i y) φ (𝓝 0)) :
    Tendsto (fun i => test l h f (F i) x-test l h f (G i) x) φ (𝓝 0) := by
  obtain ⟨K,hK⟩ := hb
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  let δ := ε/4/(1+|K|)
  have hp : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc δ hp
  have ht := poly_weak l h hf hg hd p hx
  filter_upwards [hf,hg,hK,(hd _ hx).eventually_lt_const zero_lt_one,
    Metric.tendsto_nhds.mp ht (ε/4) (by positivity)] with i hi hj hb hh he
  have hm (H : ℝ → ℝ) (hH : CM H) (hu : H x ≤ 1+|K|) :
      |test l h (fun u => p.eval u) H x - test l h f H x| ≤ ε/4 := by
    refine (test_bound l h hH hx p.continuous.continuousOn hc
      (fun u hu => (hp' u hu).le)).trans ?_
    exact (mul_le_mul_of_nonneg_left hu hp.le).trans_eq (div_mul_cancel₀ _ (by positivity))
  have h₁ := abs_le.mp (hm _ hi (by linarith [le_abs_self K]))
  have h₂ := abs_le.mp (hm _ hj (by linarith [le_abs_self K]))
  rw [Real.dist_eq,sub_zero] at he ⊢
  exact abs_lt.mpr (by constructor <;> linarith [(abs_lt.mp he).1,(abs_lt.mp he).2,h₁.1,h₁.2,
    h₂.1,h₂.2])

end HawkingRadiation.Heat.Trials
