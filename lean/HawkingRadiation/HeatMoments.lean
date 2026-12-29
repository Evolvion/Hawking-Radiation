import HawkingRadiation.HeatTrials

/-! # Moments and continuous tests for the positive operators -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Trials
open Slab

variable {F G f g : ℝ → ℝ} {x c : ℝ} (l h : Step)

def hits : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,F => F
  | k+1,F => hits k (win l h F)

private theorem shifted_index {i n : ℕ} (hi : i ≤ n) (hn : 0 < n) (k : ℕ) :
    |(((i:ℝ)+1)/(n+1))^k - ((i:ℝ)/n)^k| ≤ 1/(n+1:ℝ)*k := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hi' : (i:ℝ) ≤ n := by exact_mod_cast hi
  have h₁ := index_mem hi
  have h₂ : ((i:ℝ)+1)/(n+1) ∈ Icc (0:ℝ) 1 := by
    simpa only [Nat.cast_succ] using index_mem (Nat.succ_le_succ hi)
  have he : |((i:ℝ)+1)/(n+1)-i/n| ≤ 1/(n+1:ℝ) := by
    rw [abs_le]
    constructor <;> field_simp <;> linarith
  have hm : max |((i:ℝ)+1)/(n+1)| |(i:ℝ)/n| ≤ 1 := by
    rw [abs_of_nonneg h₂.1,abs_of_nonneg h₁.1]
    exact max_le h₂.2 h₁.2
  exact (abs_pow_sub_pow_le _ _ _).trans ((mul_le_of_le_one_right (by positivity)
    (pow_le_one₀ (by positivity) hm)).trans (mul_le_mul_of_nonneg_right he (by positivity)))

theorem moment (hf : CM F) (hx : 0 < x) (k : ℕ) :
    Tendsto (sample l h (fun u => u^k) F x) atTop (𝓝 (hits l h k F x)) := by
  induction k generalizing F with
  | zero =>
    simp only [hits,pow_zero]
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [sample,tree_const,one_mul]
  | succ k ih =>
    have hw := win_cm l h hf
    have hu := (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (k:ℝ)).mul_const (win l h F x)
    rw [zero_mul,zero_mul] at hu
    have hv : Tendsto (fun n => sample l h (fun u => u^(k+1)) F x (n+1) -
        sample l h (fun u => u^k) (win l h F) x n) atTop (𝓝 0) := by
      refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
        (tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _) ?_)
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [Function.comp_apply, show (fun u : ℝ => u^(k+1)) = fun u => u*u^k by
        funext u; rw [pow_succ'],mark l h n (fun u => u^k)]
      exact tree_bound l h _ _ hw hx (fun _ hi => shifted_index (by simpa using hi) hn k)
    apply (tendsto_add_atTop_iff_nat 1).mp
    have hz := hv.add (ih hw)
    simp only [sub_add_cancel,zero_add] at hz
    exact hz

theorem poly_limit (hf : CM F) (hx : 0 < x) (p : Polynomial ℝ) :
    ∃ a : ℝ, Tendsto (sample l h (fun u => p.eval u) F x) atTop (𝓝 a) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    refine ⟨a+b,(ha.add hb).congr' ?_⟩
    filter_upwards with n
    simp only [Polynomial.eval_add,sample]
    exact (tree_add _ _ _ _ _ _ _ _).symm
  | monomial k a =>
    refine ⟨_, ((moment l h hf hx k).const_mul a).congr' ?_⟩
    filter_upwards with n
    simp only [Polynomial.eval_monomial,sample]
    exact (tree_scale _ _ _ _ _ _ _ _).symm

theorem sample_limit (hf : CM F) (hx : 0 < x) (hc : ContinuousOn f (Icc 0 1)) :
    Tendsto (sample l h f F x) atTop (𝓝 (test l h f F x)) := by
  apply tendsto_nhds_limUnder
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr ?_
  intro ε hε
  have hp : 0 ≤ F x := hf [] x hx
  let δ := ε/4/(1+F x)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc δ hd
  have hb (n : ℕ) : |sample l h (fun u => p.eval u) F x n - sample l h f F x n| ≤ ε/4 := by
    refine (sample_bound l h hf hx (fun u hu => (hp' u hu).le) n).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨a,ha⟩ := poly_limit l h hf hx p
  obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 ha (ε/4) (by positivity))
  refine ⟨N,?_⟩
  intro m hm n hn
  have hu := hN m hm
  have hv := hN n hn
  rw [Real.dist_eq] at hu hv ⊢
  exact abs_lt.mpr (by constructor <;> linarith only [(abs_lt.mp hu).1,(abs_lt.mp hu).2,
    (abs_lt.mp hv).1,(abs_lt.mp hv).2,(abs_le.mp (hb m)).1,(abs_le.mp (hb m)).2,
    (abs_le.mp (hb n)).1,(abs_le.mp (hb n)).2])

theorem test_bound (hf : CM F) (hx : 0 < x) (hc : ContinuousOn f (Icc 0 1))
    (hd : ContinuousOn g (Icc 0 1)) (he : ∀ u ∈ Icc (0:ℝ) 1, |f u - g u| ≤ c) :
    |test l h f F x - test l h g F x| ≤ c * F x := by
  apply le_of_tendsto ((sample_limit l h hf hx hc).sub (sample_limit l h hf hx hd)).abs
  exact Eventually.of_forall (sample_bound l h hf hx he)

theorem test_sub (hf : CM F) (hg : CM G) (hx : 0 < x)
    (hc : ContinuousOn f (Icc 0 1)) :
    test l h f (fun u => F u-G u) x = test l h f F x - test l h f G x := by
  apply Tendsto.limUnder_eq
  apply ((sample_limit l h hf hx hc).sub (sample_limit l h hg hx hc)).congr'
  filter_upwards with n
  exact (tree_sub _ _ _ _ _ _ _ _).symm

theorem test_mono (hf : CM F) (hg : CM G) (ho : CM (fun u => G u-F u))
    (hx : 0 < x) (hc : ContinuousOn f (Icc 0 1)) (hp : ∀ u ∈ Icc (0:ℝ) 1, 0 ≤ f u) :
    test l h f F x ≤ test l h f G x := by
  rw [← sub_nonneg, ← test_sub l h hg hf hx hc]
  apply ge_of_tendsto (sample_limit l h ho hx hc)
  filter_upwards with n
  have hu := sample_mono l h ho hx (g := f) (f := fun _ => 0) hp n
  simpa only [sample,tree_const,zero_mul] using hu

theorem test_linear (hf : CM F) (hx : 0 < x) (c : ℝ) :
    win l h F x - c*F x ≤ test l h (fun u => max (u-c) 0) F x := by
  apply ge_of_tendsto (sample_limit l h hf hx (by fun_prop))
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine le_trans ?_ (sample_mono l h hf hx (f := fun u => u-c)
    (g := fun u => max (u-c) 0) (fun u _ => le_max_left _ _) n)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have he (u : ℝ) : u-c = u*1 + -c := by ring
  simp_rw [he]
  rw [sample,tree_add l h _ _ _ _ (fun j => (j:ℝ)/m.succ*1) (fun _ => -c),tree_const]
  change _ ≤ sample l h (fun u => u*1) F x (m+1) + _
  rw [mark l h m (fun _ => 1),tree_const]
  exact le_of_eq (by ring)

end HawkingRadiation.Heat.Trials
