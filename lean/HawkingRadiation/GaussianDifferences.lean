import HawkingRadiation.GaussianJensen

/-! Difference calculus for the Gaussian ordering theorem. Working directly
with equally spaced positive squared frequencies avoids differentiating any
amplitude with respect to the spectral parameter. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter
open scoped Topology

/-- Left minus right, so a decreasing exponential has positive differences. -/
def diff (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, i => f i
  | n+1, i => diff f n i - diff f n (i+1)

lemma diff_sub (f g : ℕ → ℝ) (n i : ℕ) :
    diff (fun j => f j - g j) n i = diff f n i - diff g n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [diff,ih]; ring

lemma diff_scale (c : ℝ) (f : ℕ → ℝ) (n i : ℕ) :
    diff (fun j => c*f j) n i = c*diff f n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp only [diff,ih]; ring

lemma diff_const (c : ℝ) (n i : ℕ) : diff (fun _ => c) (n+1) i = 0 := by
  induction n generalizing i with
  | zero => simp [diff]
  | succ n ih => rw [diff,ih,ih,sub_zero]

lemma diff_step (f : ℕ → ℝ) (n i : ℕ) :
    diff (fun j => f j-f (j+1)) n i = diff f (n+1) i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [diff, ih, ih, ← diff]

lemma diff_shift (f : ℕ → ℝ) (n i : ℕ) :
    diff (fun j => f (j+1)) n i = diff f n (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [diff,ih,ih,← diff]

private lemma product_step (f g : ℕ → ℝ) (n i : ℕ) :
    diff (fun j => f j*g j) (n+1) i =
      diff (fun j => f j*(g j-g (j+1))) n i +
      diff (fun j => (f j-f (j+1))*g (j+1)) n i := by
  rw [← diff_step]
  have he (j : ℕ) : f j*g j - f (j+1)*g (j+1) =
      f j*(g j-g (j+1)) - (-1)*((f j-f (j+1))*g (j+1)) := by ring
  simp_rw [he]
  rw [diff_sub,diff_scale]
  ring

lemma diff_product {f g : ℕ → ℝ} {n i : ℕ}
    (h : ∀ j l : ℕ, j+l=n → 0 ≤ diff f j i * diff g l (i+j)) :
    0 ≤ diff (fun j => f j*g j) n i := by
  induction n generalizing f g i with
  | zero => exact h 0 0 rfl
  | succ n ih =>
    rw [product_step]
    apply add_nonneg
    · refine ih (f := f) (g := fun j => g j-g (j+1)) ?_
      intro j l hj
      rw [diff_step]
      exact h j _ (by omega)
    · refine ih (f := fun j => f j-f (j+1)) (g := fun j => g (j+1)) ?_
      intro j l hj
      rw [diff_step,diff_shift]
      exact h (j+1) _ (by omega)

lemma diff_product_strict {f g : ℕ → ℝ} {n i : ℕ}
    (h : ∀ j l : ℕ, j+l=n → 0 ≤ diff f j i * diff g l (i+j))
    (h₀ : 0 < f i*diff g n i) :
    0 < diff (fun j => f j*g j) n i := by
  induction n generalizing g with
  | zero => exact h₀
  | succ n ih =>
    rw [product_step]
    apply add_pos_of_pos_of_nonneg
    · refine ih (g := fun j => g j-g (j+1)) ?_ ?_
      · intro j l hj
        rw [diff_step]
        exact h j _ (by omega)
      · rw [diff_step]
        exact h₀
    · refine diff_product (f := fun j => f j-f (j+1)) (g := fun j => g (j+1)) ?_
      intro j l hj
      rw [diff_step,diff_shift]
      exact h (j+1) _ (by omega)

lemma diff_product_neg {f g : ℕ → ℝ} {n i : ℕ}
    (h : ∀ j l : ℕ, j+l=n → diff f j i * diff g l (i+j) ≤ 0) :
    diff (fun j => f j*g j) n i ≤ 0 := by
  have he := diff_product (n := n) (i := i) (f := fun j => -1*f j) (g := g)
    (by intro j l hj; rw [diff_scale]; linarith only [h j l hj])
  simp only [mul_assoc] at he
  rw [diff_scale] at he
  linarith

def positiveDiff (f : ℕ → ℝ) := ∀ n i, 0 ≤ diff f n i

lemma positiveDiff.mul {f g : ℕ → ℝ} (hf : positiveDiff f) (hg : positiveDiff g) :
    positiveDiff (fun i => f i*g i) :=
  fun _ _ => diff_product (fun _ _ _ => mul_nonneg (hf _ _) (hg _ _))

/-- The angular fractions are positive under all finite differences. -/
lemma positiveDiff.fraction {f : ℕ → ℝ} (hf : positiveDiff f) (h : ∀ i, f i < 1) :
    positiveDiff (fun i => f i / (1-f i)) := by
  let g (i : ℕ) := (1-f i)⁻¹
  have hg (n i : ℕ) : 0 ≤ diff g n i := by
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      cases n with
      | zero => exact inv_nonneg.mpr (sub_nonneg.mpr (h i).le)
      | succ n =>
        have he (j : ℕ) : g j-g (j+1) = (f j-f (j+1))*(g j*g (j+1)) := by
          unfold g
          have h₁ := sub_pos.mpr (h j)
          have h₂ := sub_pos.mpr (h (j+1))
          field_simp
          ring
        rw [← diff_step]
        simp_rw [he]
        apply diff_product (f := fun j => f j-f (j+1)) (g := fun j => g j*g (j+1))
        intro j l hj
        rw [diff_step]
        refine mul_nonneg (hf _ _) (diff_product (f := g) (g := fun j => g (j+1)) ?_)
        intro a b hab
        rw [diff_shift]
        exact mul_nonneg (ih a (by omega) _) (ih b (by omega) _)
  simp_rw [div_eq_mul_inv]
  exact hf.mul hg

lemma diff_deriv {f : ℕ → ℝ → ℝ} {g : ℕ → ℝ} {x : ℝ}
    (h : ∀ i, HasDerivAt (f i) (g i) x) (n i : ℕ) :
    HasDerivAt (fun y => diff (fun j => f j y) n i) (diff g n i) x := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact (ih i).sub (ih (i+1))

lemma diff_cont {f : ℕ → ℝ → ℝ} {s : Set ℝ}
    (h : ∀ i, ContinuousOn (f i) s) (n i : ℕ) :
    ContinuousOn (fun y => diff (fun j => f j y) n i) s := by
  induction n generalizing i with
  | zero => exact h i
  | succ n ih => exact (ih i).sub (ih (i+1))

lemma diff_integral {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (h : ∀ i, IntervalIntegrable (f i) volume a b) (n i : ℕ) :
    IntervalIntegrable (fun y => diff (fun j => f j y) n i) volume a b ∧
    diff (fun j => ∫ y in a..b, f j y) n i =
      ∫ y in a..b, diff (fun j => f j y) n i := by
  induction n generalizing i with
  | zero => exact ⟨h i,rfl⟩
  | succ n ih =>
    refine ⟨(ih i).1.sub (ih (i+1)).1,?_⟩
    rw [diff,(ih i).2,(ih (i+1)).2,← intervalIntegral.integral_sub (ih i).1 (ih (i+1)).1]
    rfl

def grid (x d : ℝ) (i : ℕ) := x+i*d

lemma grid_pos {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (i : ℕ) :
    0 < grid x d i := by unfold grid; positivity

lemma grid_next (x d : ℝ) (i : ℕ) : grid x d (i+1) = d+grid x d i := by
  unfold grid
  push_cast
  ring

lemma grid_diff {x d : ℝ} (hd : 0 < d) (n i : ℕ) :
    diff (grid x d) (n+1) i ≤ 0 := by
  rw [← diff_step, show (fun j => grid x d j-grid x d (j+1)) = (fun _ => -d) by
    funext j; rw [grid_next]; ring]
  cases n with
  | zero => exact neg_nonpos.mpr hd.le
  | succ n => rw [diff_const]

lemma diff_square_strict {f : ℕ → ℝ} {n i : ℕ} (h : ∀ i, 0 < f i)
    (hi : ∀ j < n, ∀ i, diff f (j+1) i ≤ 0) (hn : 0 < diff f (n+1) i) :
    0 < diff (fun j => f j*f j) (n+1) i := by
  refine diff_product_strict (fun j l hj => ?_) (mul_pos (h i) hn)
  cases j with
  | zero =>
    rw [zero_add] at hj
    subst l
    exact (mul_pos (h i) hn).le
  | succ j =>
    cases l with
    | zero =>
      rw [add_zero] at hj
      rw [hj]
      exact (mul_pos hn (h _)).le
    | succ l =>
      exact mul_nonneg_of_nonpos_of_nonpos (hi j (by omega) _) (hi l (by omega) _)

lemma grid_sqrt_diff {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (n i : ℕ) :
    diff (fun j => √(grid x d j)) (n+1) i ≤ 0 := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_contra! hh
    have hu := diff_square_strict (f := fun j => √(grid x d j))
      (fun j => sqrt_pos.mpr (grid_pos hx hd j)) ih hh
    simp_rw [Real.mul_self_sqrt (grid_pos hx hd _).le] at hu
    exact (grid_diff hd n i).not_gt hu

/-- All forward grids sample a function with nonnegative alternating differences. -/
def DifferencePositive (f : ℝ → ℝ) :=
  ∀ x d, 0 < x → 0 < d → positiveDiff (fun i => f (grid x d i))

lemma DifferencePositive.nonneg {f : ℝ → ℝ} (h : DifferencePositive f) {x : ℝ}
    (hx : 0 < x) : 0 ≤ f x := by
  simpa only [diff,grid,Nat.cast_zero,zero_mul,add_zero] using h x 1 hx zero_lt_one 0 0

end HawkingRadiation.Uniform
