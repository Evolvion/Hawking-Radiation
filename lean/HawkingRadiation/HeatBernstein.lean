import HawkingRadiation.Throat
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Alternating finite differences on the positive half-line

Positive differences are taken in the order f(x) - f(x+h), with
possibly different positive steps. This form of complete monotonicity
passes to arbitrary pointwise limits and commutes with the spatial
ODEs without any mixed differentiation hypotheses.
-/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Heat

abbrev Step := {h : ℝ // 0 < h}
abbrev Steps := List Step

def diff (h : Step) (f : ℝ → ℝ) (x : ℝ) := f x - f (x+h.val)

def delta : Steps → (ℝ → ℝ) → ℝ → ℝ
  | [], f => f
  | h :: l, f => delta l (diff h f)

def CM (f : ℝ → ℝ) := ∀ l : Steps, ∀ x : ℝ, 0 < x → 0 ≤ delta l f x

def inc (h : Step) (f : ℝ → ℝ) (x : ℝ) := f (x+h.val) - f x

def Bernstein (f : ℝ → ℝ) := (∀ x : ℝ, 0 < x → 0 ≤ f x) ∧ ∀ h : Step, CM (inc h f)

variable {f g : ℝ → ℝ} {x c : ℝ} {l : Steps} {n : ℕ}

theorem delta_congr (l : Steps) (hx : 0 < x)
    (he : ∀ y, 0 < y → f y = g y) : delta l f x = delta l g x := by
  induction l generalizing f g with
  | nil => exact he _ hx
  | cons h t ih =>
    apply ih
    intro y hy
    rw [diff, diff, he y hy, he _ (add_pos hy h.property)]

theorem delta_sub (l : Steps) (f g : ℝ → ℝ) (x : ℝ) :
    delta l (fun y => f y - g y) x = delta l f x - delta l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons h t ih =>
    have he : diff h (fun y => f y - g y) = fun y => diff h f y - diff h g y := by
      ext y
      unfold diff
      ring
    simp only [delta,he,ih]

theorem delta_add (l : Steps) (f g : ℝ → ℝ) (x : ℝ) :
    delta l (fun y => f y + g y) x = delta l f x + delta l g x := by
  induction l generalizing f g with
  | nil => rfl
  | cons h t ih =>
    have he : diff h (fun y => f y + g y) = fun y => diff h f y + diff h g y := by
      ext y
      unfold diff
      ring
    simp only [delta,he,ih]

theorem delta_scale (l : Steps) (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    delta l (fun y => c * f y) x = c * delta l f x := by
  induction l generalizing f with
  | nil => rfl
  | cons h t ih =>
    have he : diff h (fun y => c * f y) = fun y => c * diff h f y := by
      ext y
      unfold diff
      ring
    simp only [delta,he,ih]

theorem delta_neg (l : Steps) (f : ℝ → ℝ) (x : ℝ) :
    delta l (fun y => -f y) x = -delta l f x := by simpa using delta_scale l (-1) f x

theorem delta_shift (l : Steps) (f : ℝ → ℝ) (x c : ℝ) :
    delta l (fun y => f (y+c)) x = delta l f (x+c) := by
  induction l generalizing f with
  | nil => rfl
  | cons h t ih =>
    have he : diff h (fun y => f (y+c)) = fun y => diff h f (y+c) := by
      ext y
      unfold diff
      rw [add_right_comm]
    simp only [delta,he,ih]

theorem delta_cons (h : Step) (l : Steps) (f : ℝ → ℝ) (x : ℝ) :
    delta (h::l) f x = delta l f x - delta l f (x+h.val) := by
  rw [delta]
  unfold diff
  rw [delta_sub,delta_shift]

theorem delta_zero (l : Steps) (x : ℝ) : delta l (fun _ => 0) x = 0 := by
  simpa using delta_scale l 0 (fun _ => 1) x

theorem CM.const (hc : 0 ≤ c) : CM (fun _ => c) := by
  intro l x _
  cases l with
  | nil => exact hc
  | cons h l => rw [delta]; unfold diff; simp [delta_zero]

/-- Positivity at orders strictly below n. -/
def Below (n : ℕ) (f : ℝ → ℝ) :=
  ∀ l : Steps, l.length < n → ∀ x, 0 < x → 0 ≤ delta l f x

theorem Below.mono (h : Below n f) {m : ℕ} (hm : m ≤ n) : Below m f :=
  fun l hl => h l (hl.trans_le hm)

theorem Below.shift (hf : Below n f) (h : Step) : Below n (fun x => f (x+h.val)) := by
  intro l hl x hx
  rw [delta_shift]
  exact hf l hl _ (add_pos hx h.property)

theorem Below.diff (hf : Below (n+1) f) (h : Step) : Below n (diff h f) :=
  fun l hl => hf (h::l) (by simpa)

theorem delta_product (h : Step) (l : Steps) (f g : ℝ → ℝ) (x : ℝ) :
    delta (h::l) (fun y => f y*g y) x =
      delta l (fun y => diff h f y * g y) x +
      delta l (fun y => f (y+h.val) * diff h g y) x := by
  have he : diff h (fun y => f y*g y) = fun y =>
      diff h f y*g y + f (y+h.val)*diff h g y := by
    ext y
    unfold diff
    ring
  rw [delta,he,delta_add]

theorem Below.mul (hf : Below n f) (hg : Below n g) : Below n (fun x => f x * g x) := by
  induction n generalizing f g with
  | zero => exact fun _ hl => (Nat.not_lt_zero _ hl).elim
  | succ n ih =>
    intro l hl x hx
    cases l with
    | nil => exact mul_nonneg (hf [] hl x hx) (hg [] hl x hx)
    | cons h t =>
      rw [delta_product]
      have ht : t.length < n := by simpa using hl
      exact add_nonneg (ih (hf.diff h) (hg.mono n.le_succ) _ ht x hx)
        (ih ((hf.shift h).mono n.le_succ) (hg.diff h) _ ht x hx)

theorem CM.mul (hf : CM f) (hg : CM g) : CM (fun x => f x*g x) := by
  intro l
  have hp : Below (l.length+1) f := fun t _ => hf t
  exact hp.mul (fun t _ => hg t) l l.length.lt_succ_self

theorem CM.scale (hf : CM f) (hc : 0 ≤ c) : CM (fun x => c * f x) :=
  (CM.const hc).mul hf

/-- Bernstein signs through order n, without restricting the value. -/
def Rising (n : ℕ) (f : ℝ → ℝ) := ∀ h : Step, Below n (inc h f)

theorem Rising.shift (hf : Rising n f) (h : Step) : Rising n (fun x => f (x+h.val)) := by
  intro t
  have he : inc t (fun x => f (x+h.val)) = fun x => inc t f (x+h.val) := by
    ext x
    unfold inc
    rw [add_right_comm]
  rw [he]
  exact (hf t).shift h

theorem Rising.add (hf : Rising n f) (hg : Rising n g) : Rising n (fun x => f x + g x) := by
  intro t l hl x hx
  have he : inc t (fun x => f x + g x) = fun x => inc t f x + inc t g x := by
    ext y
    unfold inc
    ring
  rw [he,delta_add]
  exact add_nonneg (hf t l hl x hx) (hg t l hl x hx)

theorem Rising.scale (hf : Rising n f) (hc : 0 ≤ c) : Rising n (fun x => c * f x) := by
  intro t l hl x hx
  have he : inc t (fun x => c * f x) = fun x => c * inc t f x := by
    ext y
    unfold inc
    ring
  rw [he,delta_scale]
  exact mul_nonneg hc (hf t l hl x hx)

theorem Rising.const (n : ℕ) (c : ℝ) : Rising n (fun _ => c) := by
  intro h l _ x _
  unfold inc
  simp [delta_zero]

/-- In a product of an increasing Bernstein coefficient and a CM
unknown, all terms other than the highest difference of the unknown
have the good sign. The coefficient is evaluated at a shifted energy. -/
theorem product_upper (l : Steps) (hx : 0 < x)
    (hf : Rising l.length f) (hg : Below l.length g) :
    ∃ y : ℝ, 0 < y ∧ delta l (fun z => f z * g z) x ≤ f y * delta l g x := by
  induction l generalizing f g with
  | nil => exact ⟨x,hx,le_rfl⟩
  | cons h t ih =>
    have hp := ((hf h).mul hg) t (by simp) x hx
    have hu : Rising t.length (fun x => f (x+h.val)) :=
      fun u => (hf.shift h u).mono (by simp)
    obtain ⟨y,hy,hw⟩ := ih hu (hg.diff h)
    have he : (fun z => diff h f z * g z) = fun z => -(inc h f z * g z) := by
      ext z
      unfold diff inc
      ring
    refine ⟨y+h.val,add_pos hy h.property,?_⟩
    rw [delta_product,he,delta_neg,delta]
    exact (add_le_of_nonpos_left (neg_nonpos.mpr hp)).trans hw

theorem product_nonpos (l : Steps) (hx : 0 < x)
    (hf : Rising l.length f) (hg : Below l.length g)
    (hp : ∀ y, 0 < y → 0 ≤ f y) (h : delta l g x ≤ 0) :
    delta l (fun z => f z * g z) x ≤ 0 := by
  obtain ⟨y,hy,hu⟩ := product_upper l hx hf hg
  exact hu.trans (mul_nonpos_of_nonneg_of_nonpos (hp _ hy) h)

theorem rising_all (h : ∀ n : ℕ, Rising n f → ∀ t : Step, ∀ l : Steps, l.length = n →
    ∀ x, 0 < x → 0 ≤ delta l (inc t f) x) (t : Step) : CM (inc t f) := by
  have hu : ∀ n, Rising n f := by
    intro n
    induction n with
    | zero => exact fun _ _ hl => (Nat.not_lt_zero _ hl).elim
    | succ n ih =>
      intro u l hl
      rcases (Nat.le_of_lt_succ hl).eq_or_lt with he|he
      · exact h n ih u l he
      exact ih u l he
  intro l
  exact hu (l.length+1) t l l.length.lt_succ_self

/-- The constant-radius lead supplies the initial Bernstein function.
The proof uses only the difference of the two squared values. -/
theorem sqrt_bernstein : Bernstein sqrt := by
  refine ⟨fun x _ => sqrt_nonneg x,rising_all ?_⟩
  intro n hf h l hl x hx
  subst n
  let p := fun y => sqrt y + sqrt (y+h.val)
  obtain ⟨y,hy,hu⟩ := product_upper l hx (hf.add (hf.shift h)) (hf h)
  have he (z : ℝ) (hz : 0 < z) : p z * inc h sqrt z = h.val := by
    unfold p inc
    linarith only [sq_sqrt hz.le, sq_sqrt (add_pos hz h.property).le]
  change delta l (fun z => p z * inc h sqrt z) x ≤ p y * delta l (inc h sqrt) x at hu
  rw [delta_congr (g := fun _ => h.val) l hx he] at hu
  exact nonneg_of_mul_nonneg_right ((CM.const h.property.le l x hx).trans hu)
    (add_pos_of_pos_of_nonneg (sqrt_pos.mpr hy) (sqrt_nonneg _))

theorem delta_tendsto {ι : Type*} {p : Filter ι} {F : ι → ℝ → ℝ} (l : Steps)
    (hx : 0 < x) (h : ∀ y, 0 < y → Tendsto (fun i => F i y) p (𝓝 (f y))) :
    Tendsto (fun i => delta l (F i) x) p (𝓝 (delta l f x)) := by
  induction l generalizing x with
  | nil => exact h x hx
  | cons t l ih =>
    simp_rw [delta_cons]
    exact (ih hx).sub (ih (add_pos hx t.property))

theorem CM.limit {ι : Type*} {p : Filter ι} [p.NeBot] {F : ι → ℝ → ℝ}
    (hcm : ∀ᶠ i in p, CM (F i)) (h : ∀ x, 0 < x → Tendsto (fun i => F i x) p (𝓝 (f x))) :
    CM f := fun l x hx =>
  ge_of_tendsto (delta_tendsto l hx h) (hcm.mono fun _ hi => hi l x hx)

theorem CM.neg_deriv (hf : CM f) (hd : ∀ x, 0 < x → HasDerivAt f (g x) x) :
    CM (fun x => -g x) := by
  apply CM.limit (p := 𝓝[>] (0:ℝ)) (F := fun h y => h⁻¹ * (f y - f (y+h)))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact CM.scale (f := diff ⟨h,hh⟩ f) (fun l => hf (⟨h,hh⟩::l)) (inv_nonneg.mpr (le_of_lt hh))
  · intro y hy
    simpa only [smul_eq_mul, ← mul_neg,neg_sub] using
      (hd y hy).tendsto_slope_zero_right.neg

theorem Bernstein.deriv_cm (hf : Bernstein f) (hd : ∀ x, 0 < x → HasDerivAt f (g x) x) :
    CM g := by
  apply CM.limit (p := 𝓝[>] (0:ℝ)) (F := fun h y => h⁻¹ * (f (y+h) - f y))
  · filter_upwards [self_mem_nhdsWithin] with h hh
    exact (hf.2 ⟨h,hh⟩).scale (inv_nonneg.mpr (le_of_lt hh))
  · intro y hy
    exact (hd y hy).tendsto_slope_zero_right

/-- Smoothness in energy alone converts the finite differences into all
the usual derivative inequalities. -/
theorem CM.alternating (hf : CM f) (hs : ContDiffOn ℝ ∞ f (Ioi 0))
    (n : ℕ) (hx : 0 < x) : 0 ≤ (-1:ℝ)^n * iteratedDeriv n f x := by
  have hd (m : ℕ) (y : ℝ) (hy : 0 < y) :
      HasDerivAt (iteratedDeriv m f) (iteratedDeriv (m+1) f y) y := by
    rw [iteratedDeriv_succ]
    have hu := hs.differentiableOn_iteratedDerivWithin (m := m) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))
      (isOpen_Ioi.uniqueDiffOn)
    exact ((hu.congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm).differentiableAt
      (Ioi_mem_nhds hy)).hasDerivAt
  have hp (m : ℕ) : CM (fun y => (-1:ℝ)^m * iteratedDeriv m f y) := by
    induction m with
    | zero => simpa
    | succ m ih =>
      have hu := ih.neg_deriv (g := fun y => (-1:ℝ)^m * iteratedDeriv (m+1) f y)
        (fun y hy => (hd m y hy).const_mul _)
      simpa only [pow_succ,mul_neg_one,neg_mul] using hu
  exact hp n [] x hx

theorem Bernstein.alternating (hf : Bernstein f) (hs : ContDiffOn ℝ ∞ f (Ioi 0))
    (n : ℕ) (hx : 0 < x) : 0 ≤ (-1:ℝ)^n * iteratedDeriv (n+1) f x := by
  have hd := hf.deriv_cm (g := deriv f) fun _ hx =>
    ((hs.contDiffAt (Ioi_mem_nhds hx)).differentiableAt (by simp)).hasDerivAt
  rw [iteratedDeriv_succ']
  exact hd.alternating (hs.deriv_of_isOpen isOpen_Ioi (by simp)) n hx

/-- Spatial derivatives commute with mixed finite energy differences. -/
theorem delta_deriv {F : ℝ → ℝ → ℝ} {G : ℝ → ℝ} {a : ℝ} (l : Steps) (hx : 0 < x)
    (hd : ∀ y, 0 < y → HasDerivAt (fun r => F r y) (G y) a) :
    HasDerivAt (fun r => delta l (F r) x) (delta l G x) a := by
  induction l generalizing x with
  | nil => exact hd x hx
  | cons h t ih =>
    simp_rw [delta_cons]
    exact (ih hx).fun_sub (ih (add_pos hx h.property))

theorem delta_continuous {F : ℝ → ℝ → ℝ} {S : Set ℝ} (l : Steps) (hx : 0 < x)
    (hc : ∀ y, 0 < y → ContinuousOn (fun r => F r y) S) :
    ContinuousOn (fun r => delta l (F r) x) S := by
  induction l generalizing x with
  | nil => exact hc x hx
  | cons h t ih =>
    simp_rw [delta_cons]
    exact (ih hx).sub (ih (add_pos hx h.property))

end HawkingRadiation.Heat
