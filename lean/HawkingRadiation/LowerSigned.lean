import HawkingRadiation.LowerLimit
import Mathlib.MeasureTheory.Function.L1Space.Integrable

/-! # Signed integral bounds and the equality case of Fatou comparison

Only the integral of the negative part of the approximating sequence
must tend to zero. At equality the lower bound alone gives strong L¹
convergence. Pointwise convergence need not be assumed.
-/

open Filter MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Lower

variable {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℝ} {p : ℕ → α → ℝ}

theorem integral_signed (hi : Integrable f m) (hp : ∀ n, Integrable (p n) m)
    (hneg : Tendsto (fun n => ∫ a, max (-(p n a)) 0 ∂m) atTop (𝓝 0))
    (hl : ∀ᵐ a ∂m, Lower (fun n => p n a) (f a)) :
    Lower (fun n => ∫ a, p n a ∂m) (∫ a, f a ∂m) := by
  let q := fun n a => max (-(p n a)) 0
  have hq : ∀ n, Integrable (q n) m := fun n =>
    (hp n).neg.sup (integrable_zero _ _ _)
  have he : Lower (fun n => ∫ a, p n a + q n a ∂m) (∫ a, f a ∂m) := by
    refine integral hi (fun n => (hp n).add (hq n)) ?_ ?_
    · intro n
      exact Eventually.of_forall fun a => by
        change 0 ≤ p n a + max (-(p n a)) 0
        linarith [le_max_left (-(p n a)) 0]
    · filter_upwards [hl] with a ha
      exact ha.mono (Eventually.of_forall fun n => le_add_of_nonneg_right (le_max_right _ _))
  have hz : Tendsto (fun n => -(∫ a, q n a ∂m)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hneg.neg
  apply (he.add_error hz).mono
  filter_upwards with n
  rw [integral_add (hp n) (hq n)]
  linarith

theorem integral_rigidity (hi : Integrable f m) (hp : ∀ n, Integrable (p n) m)
    (hneg : Tendsto (fun n => ∫ a, max (-(p n a)) 0 ∂m) atTop (𝓝 0))
    (hl : ∀ᵐ a ∂m, Lower (fun n => p n a) (f a))
    (hlim : Tendsto (fun n => ∫ a, p n a ∂m) atTop (𝓝 (∫ a, f a ∂m))) :
    Tendsto (fun n => ∫ a, |p n a - f a| ∂m) atTop (𝓝 0) := by
  let q := fun n a => min (f a) (p n a + max (-(p n a)) 0)
  have hq : ∀ n, Integrable (q n) m := fun n =>
    hi.inf ((hp n).add ((hp n).neg.sup (integrable_zero _ _ _)))
  have ht : Tendsto (fun n => ∫ a, q n a ∂m) atTop (𝓝 (∫ a, f a ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => |f a|)
      (fun n => (hq n).aestronglyMeasurable) hi.abs ?_ ?_
    · intro n
      filter_upwards with a
      rw [Real.norm_eq_abs, abs_le]
      have h₀ : 0 ≤ p n a + max (-(p n a)) 0 := by linarith [le_max_left (-(p n a)) 0]
      exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans h₀),
        (min_le_left _ _).trans (le_abs_self _)⟩
    · filter_upwards [hl] with a ha
      apply tendsto_order.mpr
      exact ⟨fun y hy => (ha y hy).mono fun n hn =>
        lt_min hy (hn.trans_le (le_add_of_nonneg_right (le_max_right _ _))),
        fun _ hy => Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_left _ _) hy⟩
  have hv : Tendsto (fun n => (∫ a, p n a ∂m) + (∫ a, f a ∂m) - 2 * (∫ a, q n a ∂m)
      + 2 * (∫ a, max (-(p n a)) 0 ∂m)) atTop (𝓝 0) := by
    convert ((hlim.add_const (∫ a, f a ∂m)).sub (ht.const_mul 2)).add (hneg.const_mul 2) using 2
    ring
  refine tendsto_const_nhds.squeeze' hv
    (Eventually.of_forall fun n => integral_nonneg fun _ => abs_nonneg _) ?_
  filter_upwards with n
  have hn : Integrable (fun a => max (-(p n a)) 0) m :=
    (hp n).neg.sup (integrable_zero _ _ _)
  have h₁ : Integrable (fun a => p n a + f a) m := (hp n).add hi
  have h₂ : Integrable (fun a => p n a + f a - 2 * q n a) m := h₁.sub ((hq n).const_mul 2)
  rw [← integral_add (hp n) hi, ← integral_const_mul, ← integral_sub h₁ ((hq n).const_mul 2),
    ← integral_const_mul, ← integral_add h₂ (hn.const_mul 2)]
  refine integral_mono ((hp n).sub hi).abs (h₂.add (hn.const_mul 2)) ?_
  intro a
  dsimp only [q, Pi.add_apply, Pi.sub_apply]
  rw [abs_le]
  constructor <;> linarith [min_le_left (f a) (p n a + max (-(p n a)) 0),
    min_le_right (f a) (p n a + max (-(p n a)) 0), le_max_right (-(p n a)) 0]

end HawkingRadiation.Lower
