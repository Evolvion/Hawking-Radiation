import HawkingRadiation.SlabWalk
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Positive localized tests on completely monotone transforms

Iterate two commuting positive operators with sum the identity. The
normalized number of successes can test continuous functions on [0,1].
This construction needs no representation theorem for an auxiliary
resolvent and works with different limits at different radii.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Trials
open Slab

variable (l h : Step)

def tree (z : ℕ → ℝ) : ℕ → ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0,j,F,x => z j * F x
  | m+1,j,F,x => tree z m (j+1) (win l h F) x + tree z m j (lose l h F) x

def sample (f : ℝ → ℝ) (F : ℝ → ℝ) (x : ℝ) (n : ℕ) :=
  tree l h (fun j => f (j/n)) n 0 F x

def test (f : ℝ → ℝ) (F : ℝ → ℝ) (x : ℝ) := limUnder atTop (sample l h f F x)

variable {F G f g : ℝ → ℝ} {z z' : ℕ → ℝ} {x c : ℝ}

theorem tree_const (m j : ℕ) (F : ℝ → ℝ) (x c : ℝ) :
    tree l h (fun _ => c) m j F x = c * F x := by
  induction m generalizing j F with
  | zero => rfl
  | succ m ih => rw [tree,ih,ih,lose]; ring

theorem tree_add (m j : ℕ) (F : ℝ → ℝ) (x : ℝ) (z z' : ℕ → ℝ) :
    tree l h (fun i => z i+z' i) m j F x =
      tree l h z m j F x + tree l h z' m j F x := by
  induction m generalizing j F with
  | zero => exact add_mul _ _ _
  | succ m ih => rw [tree,ih,ih,tree,tree]; ring

theorem tree_scale (m j : ℕ) (F : ℝ → ℝ) (x c : ℝ) (z : ℕ → ℝ) :
    tree l h (fun i => c * z i) m j F x = c*tree l h z m j F x := by
  induction m generalizing j F with
  | zero => exact mul_assoc _ _ _
  | succ m ih => rw [tree,ih,ih,tree]; ring

theorem tree_sub (m j : ℕ) (F G : ℝ → ℝ) (x : ℝ) (z : ℕ → ℝ) :
    tree l h z m j (fun y => F y-G y) x =
      tree l h z m j F x - tree l h z m j G x := by
  induction m generalizing j F G with
  | zero => exact mul_sub _ _ _
  | succ m ih =>
    have h₁ : win l h (fun y => F y-G y) = fun y => win l h F y - win l h G y := by
      funext y; unfold win; ring
    have h₂ : lose l h (fun y => F y-G y) = fun y => lose l h F y - lose l h G y := by
      funext y; unfold lose win; ring
    rw [tree,h₁,h₂,ih,ih,tree,tree]
    ring

theorem tree_mono (m j : ℕ) (hf : CM F) (hx : 0 < x)
    (hz : ∀ i, i ≤ j+m → z i ≤ z' i) :
    tree l h z m j F x ≤ tree l h z' m j F x := by
  induction m generalizing j F with
  | zero => exact mul_le_mul_of_nonneg_right (hz j le_rfl) (hf [] x hx)
  | succ m ih =>
    rw [tree,tree]
    exact add_le_add (ih _ (win_cm l h hf) (fun _ hi => hz _ (by omega)))
      (ih _ (lose_cm l h hf) (fun _ hi => hz _ (by omega)))

theorem tree_bound (m j : ℕ) (hf : CM F) (hx : 0 < x)
    (hz : ∀ i, i ≤ j+m → |z i-z' i| ≤ c) :
    |tree l h z m j F x - tree l h z' m j F x| ≤ c*F x := by
  have h₁ : tree l h z m j F x ≤ tree l h (fun i => c + z' i) m j F x :=
    tree_mono l h _ _ hf hx fun i hi => by linarith [(abs_le.mp (hz i hi)).2]
  have h₂ : tree l h z' m j F x ≤ tree l h (fun i => c + z i) m j F x :=
    tree_mono l h _ _ hf hx fun i hi => by linarith [(abs_le.mp (hz i hi)).1]
  rw [tree_add l h m j F x (fun _ => c), tree_const] at h₁ h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Mark one success. Commutation makes its position immaterial. -/
theorem tree_mark (m j : ℕ) (F : ℝ → ℝ) (x : ℝ) (z : ℕ → ℝ) :
    tree l h (fun i => (i:ℝ)*z i) (m+1) j F x =
      j * tree l h z (m+1) j F x +
      ((m:ℝ)+1) * tree l h z m (j+1) (win l h F) x := by
  induction m generalizing j F with
  | zero =>
    simp only [tree,Nat.cast_succ,Nat.cast_zero]
    ring
  | succ m ih =>
    have he : win l h (lose l h F) = lose l h (win l h F) := by
      funext y
      unfold lose win
      ring
    rw [tree,ih,ih,he]
    conv_rhs =>
      lhs; rhs; rw [tree]
    have hz : tree l h z (m+1) (j+1) (win l h F) x =
        tree l h z m (j+1+1) (win l h (win l h F)) x +
        tree l h z m (j+1) (lose l h (win l h F)) x := by rw [tree]
    rw [hz]
    push_cast
    ring

theorem tree_shift (m j : ℕ) (F : ℝ → ℝ) (x : ℝ) (z : ℕ → ℝ) :
    tree l h z m (j+1) F x = tree l h (fun i => z (i+1)) m j F x := by
  induction m generalizing j F with
  | zero => rfl
  | succ m ih => rw [tree,tree,ih,ih]

theorem mark (n : ℕ) (f F : ℝ → ℝ) (x : ℝ) :
    sample l h (fun y => y * f y) F x (n+1) =
      tree l h (fun i => f (((i:ℝ)+1)/(n+1))) n 0 (win l h F) x := by
  unfold sample
  push_cast
  have he (j : ℕ) : (j:ℝ)/(n+1)*f (j/(n+1)) = (1/(n+1))*(j*f (j/(n+1))) := by ring
  simp_rw [he]
  rw [tree_scale l h _ _ _ _ _ (fun j => (j:ℝ)*f (j/(n+1))),
    tree_mark l h _ _ _ _ (fun j => f (j/(n+1))),tree_shift]
  push_cast
  field_simp
  ring

theorem index_mem {i n : ℕ} (hi : i ≤ n) : (i:ℝ)/n ∈ Icc (0:ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  exact ⟨by positivity, (div_le_one (by positivity : 0 < (n:ℝ))).mpr (by exact_mod_cast hi)⟩

theorem sample_bound (hf : CM F) (hx : 0 < x)
    (he : ∀ u ∈ Icc (0:ℝ) 1, |f u - g u| ≤ c) (n : ℕ) :
    |sample l h f F x n-sample l h g F x n| ≤ c*F x :=
  tree_bound l h _ _ hf hx fun _ hi => he _ (index_mem (by simpa using hi))

theorem sample_mono (hf : CM F) (hx : 0 < x)
    (he : ∀ u ∈ Icc (0:ℝ) 1, f u ≤ g u) (n : ℕ) :
    sample l h f F x n ≤ sample l h g F x n :=
  tree_mono l h _ _ hf hx fun _ hi => he _ (index_mem (by simpa using hi))

end HawkingRadiation.Heat.Trials
