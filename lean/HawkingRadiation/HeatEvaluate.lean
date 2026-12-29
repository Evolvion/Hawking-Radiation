import HawkingRadiation.HeatTransform

/-! # Evaluation of a localized test on a heat diagonal -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Transform
open Trials Slab

variable {F K : ℝ → ℝ} {x : ℝ} (t : Transform F K)
include t

theorem trial (l h : Step) : Transform (win l h F) (fun u => prob l h u*K u) := by
  have he : (fun u => prob l h u*K u) =
      fun u => exp (-(l.val*u))*((1-exp (-(h.val*u)))*K u) := by
    funext u; unfold prob; ring
  rw [he]
  exact (t.drop h).shift l

theorem hit (l h : Step) (n : ℕ) :
    Transform (hits l h n F) (fun u => prob l h u^n*K u) := by
  induction n generalizing F K with
  | zero => simpa only [hits,pow_zero,one_mul] using t
  | succ n ih =>
    simp only [hits,pow_succ,mul_assoc]
    exact ih (t.trial l h)

theorem polynomial (l h : Step) (hx : 0 < x) (p : Polynomial ℝ) :
    IntegrableOn (fun u => p.eval (prob l h u) * (exp (-(x*u))*K u)) (Ioi 0) ∧
    Tendsto (sample l h (fun u => p.eval u) F x) atTop
      (𝓝 (∫ u in Ioi 0, p.eval (prob l h u) * (exp (-(x*u))*K u))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval_add,add_mul]
    rw [integral_add hp.1 hq.1]
    refine ⟨hp.1.add hq.1,(hp.2.add hq.2).congr' ?_⟩
    filter_upwards with n
    exact (tree_add _ _ _ _ _ _ _ _).symm
  | monomial n a =>
    have hu := t.hit l h n
    have he (u : ℝ) : (Polynomial.monomial n a).eval (prob l h u)*(exp (-(x*u))*K u) =
        a*(exp (-(x*u))*(prob l h u^n*K u)) := by rw [Polynomial.eval_monomial]; ring
    simp_rw [he]
    rw [integral_const_mul]
    change _ ∧ Tendsto _ _ (𝓝 (a * laplace (fun u => prob l h u^n*K u) x))
    rw [hu.value _ hx]
    refine ⟨(hu.transformable x hx).const_mul a,((moment l h t.cm hx n).const_mul a).congr' ?_⟩
    filter_upwards with m
    simp only [sample,Polynomial.eval_monomial]
    exact (tree_scale _ _ _ _ _ _ _ _).symm

theorem evaluated (l h : Step) (hx : 0 < x) {f : ℝ → ℝ} (hc : Continuous f) :
    test l h f F x = ∫ u in Ioi 0, f (prob l h u)*(exp (-(x*u))*K u) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0:ℝ) 1))
  have hi := t.transformable _ hx
  have hm : Continuous (fun u => f (prob l h u)) := hc.comp (by unfold prob; fun_prop)
  have hj : IntegrableOn (fun u => f (prob l h u)*(exp (-(x*u))*K u)) (Ioi 0) := by
    refine Integrable.mono' (hi.norm.const_mul C)
      (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ (prob_mem l h hu)) (norm_nonneg _)
  suffices hh : |test l h f F x - ∫ u in Ioi 0, f (prob l h u)*(exp (-(x*u))*K u)| ≤ 0 from
    sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  apply le_of_forall_pos_le_add
  simp only [zero_add]
  intro ε hε
  have hp : 0 ≤ F x := t.cm [] x hx
  let δ := ε/2/(1+F x)
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ*F x ≤ ε/2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hd.le).trans_eq
      (div_mul_cancel₀ _ (by positivity))
  obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn 0 1 f hc.continuousOn δ hd
  have ha := (test_bound l h t.cm hx p.continuous.continuousOn hc.continuousOn
    (fun u hu => (hp' u hu).le)).trans hd'
  obtain ⟨hk,he⟩ := t.polynomial l h hx p
  have he' : test l h (fun u => p.eval u) F x =
      ∫ u in Ioi 0, p.eval (prob l h u)*(exp (-(x*u))*K u) := he.limUnder_eq
  rw [he'] at ha
  have hb : |(∫ u in Ioi 0, p.eval (prob l h u)*(exp (-(x*u))*K u)) -
      ∫ u in Ioi 0, f (prob l h u)*(exp (-(x*u))*K u)| ≤ ε/2 := by
    rw [← integral_sub hk hj, ← norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    have hu := hi.const_mul δ
    have hz : (∫ u in Ioi 0, δ*(exp (-(x*u))*K u)) = δ*F x := by
      rw [integral_const_mul,← t.value x hx]
      rfl
    refine (integral_mono_ae (hk.sub hj).norm hu ?_).trans (hz.trans_le hd')
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hv
    simp only [Pi.sub_apply,← sub_mul,norm_mul,Real.norm_eq_abs]
    rw [abs_of_pos (exp_pos _),abs_of_nonneg (t.positive _ hv)]
    exact mul_le_mul_of_nonneg_right (hp' _ (prob_mem l h hv)).le
      (mul_nonneg (exp_pos _).le (t.positive _ hv))
  exact abs_le.mpr (by constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,
    (abs_le.mp hb).1,(abs_le.mp hb).2])

end HawkingRadiation.Heat.Transform
