import HawkingRadiation.HeatWeak
import HawkingRadiation.HeatResolventLaplace

/-! # Positive heat transforms and their localized tests -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat
open Trials Slab

/-- Only values at positive energies and positive times are used. -/
structure Transform (F K : ℝ → ℝ) : Prop where
  positive : ∀ u, 0 < u → 0 ≤ K u
  transformable : Transformable K
  value : ∀ x, 0 < x → laplace K x = F x

namespace Transform

variable {F K : ℝ → ℝ} {x : ℝ} (t : Transform F K)
include t

theorem shift (l : Step) :
    Transform (fun x => F (x+l.val)) (fun u => exp (-(l.val*u))*K u) := by
  have he (x u : ℝ) : exp (-(x*u))*(exp (-(l.val*u))*K u) =
      exp (-((x+l.val)*u))*K u := by rw [← mul_assoc,← exp_add,add_mul,neg_add]
  refine ⟨fun _ hu => mul_nonneg (exp_pos _).le (t.positive _ hu),?_,?_⟩
  · intro y hy
    simp_rw [he]
    exact t.transformable _ (add_pos hy l.property)
  intro y hy
  unfold laplace
  simp_rw [he]
  exact t.value _ (add_pos hy l.property)

theorem drop (h : Step) :
    Transform (diff h F) (fun u => (1-exp (-(h.val*u)))*K u) := by
  have he (x u : ℝ) : exp (-(x*u))*((1-exp (-(h.val*u)))*K u) =
      exp (-(x*u))*K u - exp (-(x*u))*(exp (-(h.val*u))*K u) := by ring
  have ht := t.shift h
  refine ⟨?_,?_,?_⟩
  · intro u hu
    exact mul_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_pos h.property hu).le))) (t.positive _ hu)
  · intro y hy
    simp_rw [he]
    exact (t.transformable y hy).sub (ht.transformable y hy)
  intro y hy
  unfold laplace
  simp_rw [he]
  rw [integral_sub (t.transformable y hy) (ht.transformable y hy)]
  exact congrArg₂ (· - ·) (t.value y hy) (ht.value y hy)

theorem cm : CM F := by
  intro L x hx
  induction L generalizing F K with
  | nil =>
    rw [delta,← t.value x hx]
    exact setIntegral_nonneg measurableSet_Ioi fun _ hu =>
      mul_nonneg (exp_pos _).le (t.positive _ hu)
  | cons h L ih => exact ih (t.drop h)

end Transform
end HawkingRadiation.Heat
