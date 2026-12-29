import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Lower limits without a boundedness hypothesis

The comparisons can be applied to nonnegative costs with no uniform
upper bound. We use eventual strict lower tests, so an infinite lower
limit does not require transporting all the finite formulas to EReal.
-/

open Filter MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

def Lower (F : ℕ → ℝ) (x : ℝ) : Prop :=
  ∀ y, y < x → ∀ᶠ n in atTop, y < F n

namespace Lower

variable {F G : ℕ → ℝ} {x y : ℝ}

theorem of_tendsto (h : Tendsto F atTop (𝓝 x)) : Lower F x :=
  fun _ hy => h.eventually_const_lt hy

theorem limit_le (h : Lower F x) (ht : Tendsto F atTop (𝓝 y)) : x ≤ y := by
  by_contra! hxy
  obtain ⟨z,hyz,hzx⟩ := exists_between hxy
  exact not_lt.mpr (ge_of_tendsto ht ((h z hzx).mono fun _ hz => hz.le)) hyz

theorem weaken (h : Lower F x) (hxy : y ≤ x) : Lower F y :=
  fun _ hy => h _ (hy.trans_le hxy)

theorem mono (h : Lower F x) (hfg : F ≤ᶠ[atTop] G) : Lower G x := by
  intro t ht
  filter_upwards [h t ht, hfg] with n hn hle using hn.trans_le hle

theorem add (h : Lower F x) (h' : Lower G y) : Lower (fun n => F n + G n) (x + y) := by
  intro t ht
  let d := (x + y - t)/2
  filter_upwards [h (x-d) (by unfold d; linarith), h' (y-d) (by unfold d; linarith)]
    with n hn hn'
  unfold d at hn hn'
  linarith

theorem mul_tendsto (h : Lower F x) (hg : Tendsto G atTop (𝓝 y)) (hy : 0 < y) :
    Lower (fun n => F n * G n) (x * y) := by
  intro t ht
  obtain ⟨z,hz,hz'⟩ := exists_between ((div_lt_iff₀ hy).mpr ht)
  have he := (hg.const_mul z).eventually_const_lt ((div_lt_iff₀ hy).mp hz)
  filter_upwards [he, h z hz', hg.eventually_const_lt hy] with n hn hn' hpos
  exact hn.trans (mul_lt_mul_of_pos_right hn' hpos)

theorem const_mul (h : Lower F x) (hy : 0 < y) : Lower (fun n => y * F n) (y*x) := by
  simpa only [mul_comm _ y] using h.mul_tendsto tendsto_const_nhds hy

theorem mul_nonneg (h : Lower F x) (hy : 0 ≤ y) : Lower (fun n => F n * y) (x*y) := by
  rcases hy.eq_or_lt with rfl | hy'
  · simp only [mul_zero]
    exact of_tendsto tendsto_const_nhds
  exact h.mul_tendsto tendsto_const_nhds hy'

theorem add_error (h : Lower F x) (he : Tendsto G atTop (𝓝 0)) :
    Lower (fun n => F n + G n) x := by
  simpa only [add_zero] using h.add (of_tendsto he)

theorem constant (h : ∀ᶠ n in atTop, x ≤ F n) : Lower F x :=
  (of_tendsto (tendsto_const_nhds (x := x))).mono h

/-- A real-valued Fatou inequality with an integrable lower comparison.
Only the minimum with that comparison needs a dominating function. -/
theorem integral {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℝ} {p : ℕ → α → ℝ}
    (hi : Integrable f m) (hp : ∀ n, Integrable (p n) m)
    (hn : ∀ n, 0 ≤ᵐ[m] p n) (hl : ∀ᵐ a ∂m, Lower (fun n => p n a) (f a)) :
    Lower (fun n => ∫ a, p n a ∂m) (∫ a, f a ∂m) := by
  let q := fun n a => min (f a) (p n a)
  have hq : ∀ n, Integrable (q n) m := fun n => hi.inf (hp n)
  have ht : Tendsto (fun n => ∫ a, q n a ∂m) atTop (𝓝 (∫ a, f a ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun a => |f a|)
      (fun n => (hq n).aestronglyMeasurable) hi.abs ?_ ?_
    · intro n
      filter_upwards [hn n] with a ha
      change 0 ≤ p n a at ha
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_min (neg_abs_le _) ((neg_nonpos.mpr (abs_nonneg _)).trans ha),
        (min_le_left _ _).trans (le_abs_self _)⟩
    · filter_upwards [hl] with a ha
      apply tendsto_order.mpr
      exact ⟨fun y hy => (ha y hy).mono fun n hn' => lt_min hy hn',
        fun _ hy => Eventually.of_forall fun _ => lt_of_le_of_lt (min_le_left _ _) hy⟩
  apply (of_tendsto ht).mono
  exact Eventually.of_forall fun n => integral_mono (hq n) (hp n) (fun _ => min_le_right _ _)

end Lower
end HawkingRadiation
