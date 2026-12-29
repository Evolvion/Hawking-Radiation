import HawkingRadiation.SlabResolvent

/-!
# Locating a strict resolvent gain at positive heat times

A Bernoulli trial with success function P(u)=exp(-lu)(1-exp(-hu))
and its complement both preserve complete monotonicity on the transform
side. Score n trials by the positive part of 4 wins minus n. The expected
score dominates the linear score, but is exponentially small off a compact
interval of heat times. This localizes an intermediate slab's gain using
only finite leads, without a representation theorem for the slab.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {f g : ℝ → ℝ} {x u p : ℝ}

def win (l h : Step) (f : ℝ → ℝ) (x : ℝ) := f (x+l.val) - f (x+l.val+h.val)

def lose (l h : Step) (f : ℝ → ℝ) (x : ℝ) := f x - win l h f x

def prob (l h : Step) (u : ℝ) := exp (-(l.val*u)) * (1-exp (-(h.val*u)))

def score (n j : ℕ) := max (4*(j:ℝ)-n) 0

def walk (l h : Step) (n : ℕ) : ℕ → ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, j, f, x => score n j * f x
  | m+1, j, f, x =>
    walk l h n m (j+1) (win l h f) x + walk l h n m j (lose l h f) x

def average (p : ℝ) (n : ℕ) : ℕ → ℕ → ℝ
  | 0, j => score n j
  | m+1, j => p * average p n m (j+1) + (1-p) * average p n m j

variable (l h : Step)

theorem win_cm (hf : CM f) : CM (win l h f) := by
  intro t y hy
  change 0 ≤ delta t (fun z => diff h f (z + l.val)) y
  rw [delta_shift]
  exact hf (h::t) _ (add_pos hy l.property)

theorem lose_cm (hf : CM f) : CM (lose l h f) := by
  have he : lose l h f = fun y => diff l f y + f (y+l.val+h.val) := by
    ext y; unfold lose win diff; ring
  intro t y hy
  rw [he,delta_add,delta_shift t (fun z => f (z+h.val)),delta_shift]
  exact add_nonneg (hf (l::t) _ hy) (hf t _ (add_pos (add_pos hy l.property) h.property))

theorem walk_lower (n m j : ℕ) (hf : CM f) (hx : 0 < x) :
    (4*(j:ℝ)-n)*f x + 4*m*win l h f x ≤ walk l h n m j f x := by
  induction m generalizing j f with
  | zero =>
    simp only [walk,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hf [] x hx)
  | succ m ih =>
    rw [walk]
    apply le_trans _ (add_le_add (ih (j+1) (win_cm l h hf)) (ih j (lose_cm l h hf)))
    push_cast
    unfold lose win
    exact le_of_eq (by ring)

theorem walk_nonneg (n m j : ℕ) (hf : CM f) (hx : 0 < x) :
    0 ≤ walk l h n m j f x := by
  induction m generalizing j f with
  | zero => exact mul_nonneg (le_max_right _ _) (hf [] x hx)
  | succ m ih =>
    rw [walk]
    exact add_nonneg (ih _ (win_cm l h hf)) (ih _ (lose_cm l h hf))

theorem walk_add (n m j : ℕ) (x : ℝ) (f g : ℝ → ℝ) :
    walk l h n m j (fun y => f y + g y) x = walk l h n m j f x + walk l h n m j g x := by
  induction m generalizing j f g with
  | zero => simp [walk,mul_add]
  | succ m ih =>
    have he : win l h (fun y => f y + g y) = fun y => win l h f y + win l h g y := by
      ext y; unfold win; ring
    have hu : lose l h (fun y => f y + g y) = fun y => lose l h f y + lose l h g y := by
      ext y; unfold lose; rw [he]; ring
    rw [walk,he,hu,ih,ih,walk,walk]; ring

theorem walk_limit {F : ℕ → ℝ → ℝ} (n m j : ℕ)
    (ht : ∀ y, 0 < y → Tendsto (fun i => F i y) atTop (𝓝 (f y))) (hx : 0 < x) :
    Tendsto (fun i => walk l h n m j (F i) x) atTop (𝓝 (walk l h n m j f x)) := by
  induction m generalizing j f F with
  | zero => exact (ht x hx).const_mul _
  | succ m ih =>
    have hw (y : ℝ) (hy : 0 < y) : Tendsto (fun i => win l h (F i) y)
        atTop (𝓝 (win l h f y)) :=
      (ht _ (add_pos hy l.property)).sub (ht _ (add_pos (add_pos hy l.property) h.property))
    simp only [walk]
    exact (ih (j+1) (F := fun i => win l h (F i)) hw).add
      (ih j (F := fun i => lose l h (F i)) (f := lose l h f)
        (fun y hy => (ht y hy).sub (hw y hy)))

theorem prob_mem (hu : 0 < u) : prob l h u ∈ Icc (0:ℝ) 1 := by
  have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos h.property hu).le)
  have h₂ := exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos l.property hu).le)
  exact ⟨mul_nonneg (exp_pos _).le (sub_nonneg.mpr h₁),
    (mul_le_of_le_one_right (exp_pos _).le (sub_le_self _ (exp_pos _).le)).trans h₂⟩

theorem prob_small :
    ∃ α > 0, ∃ β > 0, ∀ u, 0 < u → u ≤ α ∨ β ≤ u → prob l h u ≤ 1/32 := by
  refine ⟨1/32/h.val, div_pos (by norm_num) h.property,
    log 32 / l.val, div_pos (log_pos (by norm_num)) l.property, ?_⟩
  intro u hu hU
  unfold prob
  rcases hU with hU|hU
  · have hs := (le_div_iff₀ h.property).mp hU
    refine le_trans (mul_le_of_le_one_left
      (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos h.property hu).le)))
      (exp_le_one_iff.mpr (neg_nonpos.mpr (mul_pos l.property hu).le))) ?_
    linarith only [hs,add_one_le_exp (-(h.val*u))]
  · have hs := (div_le_iff₀ l.property).mp hU
    refine le_trans (mul_le_of_le_one_right (exp_pos _).le
      (sub_le_self _ (exp_pos _).le)) ?_
    rw [one_div, ← exp_log (by norm_num : (0:ℝ) < 32), ← exp_neg, exp_le_exp]
    linarith only [hs]

theorem average_cap (hp : p ∈ Icc (0:ℝ) 1) (n m j : ℕ) (hm : m+j ≤ n) :
    average p n m j ≤ 4*n := by
  induction m generalizing j with
  | zero =>
    simp only [average, score]
    have hj : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
    exact max_le (by linarith) (by positivity)
  | succ m ih =>
    rw [average]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (j+1) (by omega)) hp.1)
      (mul_le_mul_of_nonneg_left (ih j (by omega)) (sub_nonneg.mpr hp.2))) ?_
    exact le_of_eq (by ring)

theorem average_decay (hp : p ∈ Icc (0:ℝ) 1) (hs : p ≤ 1/32)
    (n m j : ℕ) (hm : m+j ≤ n) :
    average p n m j ≤ 4*n * (2:ℝ)^(4*j) / 2^n * (3/2)^m := by
  induction m generalizing j with
  | zero =>
    rw [average,pow_zero,mul_one,score]
    refine max_le ?_ (by positivity)
    by_cases hj : n ≤ 4*j
    · have h₁ : (j:ℝ) ≤ n := by exact_mod_cast (show j ≤ n by omega)
      have h₂ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hj
      rw [le_div_iff₀ (by positivity)]
      exact le_trans (mul_le_mul_of_nonneg_right (by linarith : 4*(j:ℝ)-n ≤ 4*n)
        (by positivity)) (mul_le_mul_of_nonneg_left h₂ (by positivity))
    have hj' : 4*(j:ℝ) ≤ n := by exact_mod_cast (show 4*j ≤ n by omega)
    exact (sub_nonpos.mpr hj').trans (by positivity)
  | succ m ih =>
    rw [average]
    refine le_trans (add_le_add (mul_le_mul_of_nonneg_left (ih (j+1) (by omega)) hp.1)
      (mul_le_mul_of_nonneg_left (ih j (by omega)) (sub_nonneg.mpr hp.2))) ?_
    rw [Nat.mul_add,pow_add,pow_succ ((3:ℝ)/2) m]
    have h₀ : 0 ≤ 4*n * (2:ℝ)^(4*j) / 2^n * (3/2)^m := by positivity
    refine le_trans (b := (1+15*p)*(4*n * (2:ℝ)^(4*j) / 2^n * (3/2)^m)) (le_of_eq (by ring)) ?_
    rw [← mul_assoc, mul_comm (1+15*p)]
    ring_nf at h₀ ⊢
    linarith only [mul_le_mul_of_nonneg_right hs h₀, h₀]

theorem average_small (hp : p ∈ Icc (0:ℝ) 1) (hs : p ≤ 1/32) (n : ℕ) :
    average p n n 0 ≤ 4*n * (3/4)^n := by
  apply (average_decay hp hs n n 0 (by omega)).trans
  rw [show (3:ℝ)/4 = (3/2)/2 by norm_num, div_pow ((3:ℝ)/2) 2 n]
  simp only [Nat.mul_zero, pow_zero,mul_one]
  exact le_of_eq (by ring)

end HawkingRadiation.Heat.Slab
