import HawkingRadiation.LeadingData
import HawkingRadiation.HeatEvaluate
import HawkingRadiation.FlatIntegral
import HawkingRadiation.FirstOrder

/-! # Cancellation of the flat diagonal's divergent constant

Take a positive energy difference before removing the wall. The limit
has a positive heat density and finite Laplace mass at every energy.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading
open Heat

def free (u : ℝ) := diagonal (fun _ => 1) u
def incrementRoot (z : Step) (x : ℝ) := sqrt (x+z.val)-sqrt x
def damp (z : Step) (u : ℝ) := 1-exp (-(z.val*u))

theorem damp_mem (z : Step) {u : ℝ} (hu : 0 < u) : damp z u ∈ Ioo (0:ℝ) 1 :=
  ⟨sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos z.property hu))),
    sub_lt_self _ (exp_pos _)⟩

theorem free_power : FinitePower (fun _ => 1) := by
  simpa only [FinitePower,one_mul] using weight_integrable

theorem free_continuous : ContinuousOn free (Ioi 0) := diagonal_continuous free_power

theorem free_nonneg (u : ℝ) : 0 ≤ free u :=
  mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

theorem root_pos (z : Step) {x : ℝ} (hx : 0 < x) : 0 < incrementRoot z x :=
  sub_pos.mpr (sqrt_lt_sqrt hx.le (lt_add_of_pos_right _ z.property))

private theorem cauchy {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun k : ℝ => x/(k^2+x)) (Ioi 0) ∧
    (∫ k : ℝ in Ioi 0, x/(k^2+x)) = π*sqrt x/2 := by
  have he := Flat.cauchy (sqrt_pos_of_pos hx)
  rw [sq_sqrt hx.le] at he
  refine ⟨?_,he⟩
  by_contra hn
  rw [integral_undef hn] at he
  exact (by positivity : 0 < π*sqrt x/2).ne he

private def integrand (z : Step) (x k u : ℝ) :=
  exp (-(x*u)) * damp z u * (k^2*exp (-u*k^2))

private theorem integrated (z : Step) {x : ℝ} (hx : 0 < x) (k : ℝ) :
    IntegrableOn (integrand z x k) (Ioi 0) ∧ (∫ u in Ioi 0, integrand z x k u) =
      (x+z.val)/(k^2+(x+z.val)) - x/(k^2+x) := by
  have hv := z.property
  have he : integrand z x k = fun u => k^2*(exp (-(k^2+x)*u)-exp (-(k^2+(x+z.val))*u)) := by
    funext u
    unfold integrand damp
    rw [show -(k^2+x)*u = -(x*u)+(-u*k^2) by ring,
      show -(k^2+(x+z.val))*u = -(x*u)+ (-(z.val*u)) + (-u*k^2) by ring]
    simp only [exp_add]
    ring
  have h₁ := neg_lt_zero.mpr (show 0 < k^2+x by positivity)
  have h₂ := neg_lt_zero.mpr (show 0 < k^2+(x+z.val) by positivity)
  have hi := integrableOn_exp_mul_Ioi h₁ 0
  have hj := integrableOn_exp_mul_Ioi h₂ 0
  rw [he]
  refine ⟨(hi.sub hj).const_mul _,?_⟩
  rw [integral_const_mul,integral_sub hi hj,integral_exp_mul_Ioi h₁,integral_exp_mul_Ioi h₂,
    mul_zero,mul_zero,exp_zero]
  field_simp
  ring

theorem free_transform (z : Step) : Transform (incrementRoot z) (fun u => damp z u*free u) := by
  have he (x : ℝ) (hx : 0 < x) :
      laplace (fun u => damp z u*free u) x = incrementRoot z x := by
    let μ : Measure ℝ := volume.restrict (Ioi 0)
    have h₁ := cauchy hx
    have h₂ := cauchy (add_pos hx z.property)
    have hn (k u : ℝ) (hu : 0 < u) : 0 ≤ integrand z x k u :=
      mul_nonneg (mul_nonneg (exp_pos _).le (damp_mem z hu).1.le) (by positivity)
    have hf : Integrable (Function.uncurry (integrand z x)) (μ.prod μ) := by
      have hm : Measurable (Function.uncurry (integrand z x)) := by
        unfold Function.uncurry integrand damp
        fun_prop
      refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
        ⟨Eventually.of_forall fun k => (integrated z hx k).1,?_⟩
      refine (h₂.1.sub h₁.1).congr ?_
      filter_upwards with k
      simp only [Pi.sub_apply,Function.uncurry]
      rw [← (integrated z hx k).2]
      apply setIntegral_congr_fun measurableSet_Ioi
      exact fun _ hu => (Real.norm_of_nonneg (hn _ _ hu)).symm
    have hh (u : ℝ) : exp (-(x*u))*(damp z u*free u) =
        2/π*(∫ k in Ioi 0, integrand z x k u) := by
      unfold free Heat.diagonal integrand
      simp only [one_mul,integral_const_mul]
      ring
    unfold laplace
    simp_rw [hh]
    rw [integral_const_mul,← integral_integral_swap hf]
    unfold μ
    simp_rw [fun k => (integrated z hx k).2]
    rw [integral_sub h₂.1 h₁.1,h₂.2,h₁.2,incrementRoot]
    field_simp
  refine ⟨fun _ hu => mul_nonneg (damp_mem z hu).1.le (free_nonneg _),?_,he⟩
  intro x hx
  by_contra hn
  have hh := he x hx
  rw [laplace,integral_undef hn] at hh
  exact (root_pos z hx).ne hh

theorem flat_difference (z : Step) {x : ℝ} (hx : 0 < x) :
    Tendsto (fun j => diff z (flat (dyad j)) x) atTop (𝓝 (incrementRoot z x)) := by
  have hd (y : ℝ) : Tendsto (fun j => sqrt y/(1+sqrt y*dyad j)) atTop (𝓝 (sqrt y)) := by
    have hu := (dyad_limit.const_mul (sqrt y)).const_add 1
    rw [mul_zero,add_zero] at hu
    simpa only [Pi.div_def,div_one] using (tendsto_const_nhds (x := sqrt y)).div hu (by norm_num : (1:ℝ) ≠ 0)
  apply ((hd (x+z.val)).sub (hd x)).congr'
  filter_upwards with j
  have hp := dyad_pos j
  have hz := z.property
  unfold flat diff
  field_simp
  ring

end HawkingRadiation.Leading
