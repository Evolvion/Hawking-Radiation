import HawkingRadiation.PackPoly

/-! # Rectangular polynomial residuals in frequency and radius -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

def stamp (B n : ℕ) : Bi →+* ℤ := eval₂RingHom (atInt B) ↑(B^n)
def value (x y : ℝ) : Bi →+* ℝ := eval₂RingHom (atReal x) y

@[simp] theorem stamp_C (B n : ℕ) (p : Un) : stamp B n (C p) = atInt B p := eval₂_C _ _
@[simp] theorem stamp_X (B n : ℕ) : stamp B n X = ↑(B^n) := eval₂_X _ _
@[simp] theorem value_C (x y : ℝ) (p : Un) : value x y (C p) = atReal x p := eval₂_C _ _
@[simp] theorem value_X (x y : ℝ) : value x y X = y := eval₂_X _ _

theorem value_deriv (p : Bi) (x y : ℝ) :
    HasDerivAt (fun z => value x z p) (value x y (derivative p)) y := by
  change HasDerivAt (fun z => eval₂ (atReal x) z p) (eval₂ _ _ _) _
  simp_rw [eval₂_eq_eval_map,← derivative_map]
  exact Polynomial.hasDerivAt _ _

structure Grid (p : Bi) (n m b : ℕ) : Prop where
  stop : ∀ i, m ≤ i → p.coeff i = 0
  cap : ∀ i, Fits (p.coeff i) n b

variable {B a b n m k l : ℕ} {p q : Bi}

theorem Grid.zero (n m b) : Grid 0 n m b :=
  ⟨by simp, by intro i; rw [coeff_zero]; exact Fits.zero _ _⟩

theorem Grid.weaken (h : Grid p n m a) (hn : n ≤ k) (hm : m ≤ l) (ha : a ≤ b) :
    Grid p k l b :=
  ⟨fun i hi => h.stop i (hm.trans hi), fun i => (h.cap i).weaken hn ha⟩

theorem Grid.empty (h : Grid p n 0 b) : p = 0 := by
  ext i : 1
  rw [h.stop i (by omega), coeff_zero]

theorem Grid.tail (h : Grid p n (m+1) b) : Grid p.divX n m b := by
  constructor
  · intro i hi
    rw [coeff_divX, h.stop _ (by omega)]
  · intro i
    rw [coeff_divX]
    exact h.cap _

theorem Grid.cons (h : Grid p n m b) {v : Un} (hv : Fits v n b) :
    Grid (X*p+C v) n (m+1) b := by
  constructor
  · rintro (_|i) hi
    · omega
    · rw [coeff_add,coeff_X_mul,h.stop i (by omega),coeff_C_succ,add_zero]
  · rintro (_|i)
    · rw [coeff_add,coeff_X_mul_zero,zero_add,coeff_C_zero]
      exact hv
    · rw [coeff_add,coeff_X_mul,coeff_C_succ,add_zero]
      exact h.cap i

theorem Grid.const {v : Un} (hv : Fits v n b) : Grid (C v) n 1 b := by
  simpa only [mul_zero,zero_add] using (Grid.zero n 0 b).cons hv

theorem Grid.add (hp : Grid p n m a) (hq : Grid q k l b) :
    Grid (p+q) (max n k) (max m l) (a+b) := by
  constructor
  · intro i hi
    rw [coeff_add,hp.stop _ (by omega),hq.stop _ (by omega),add_zero]
  · intro i
    rw [coeff_add]
    exact (hp.cap _).add (hq.cap _)

theorem Grid.neg (hp : Grid p n m a) : Grid (-p) n m a := by
  constructor
  · intro i hi
    simp [hp.stop i hi]
  · intro i
    rw [coeff_neg]
    exact (hp.cap i).neg

theorem Grid.sub (hp : Grid p n m a) (hq : Grid q k l b) :
    Grid (p-q) (max n k) (max m l) (a+b) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Fits.sum {ι : Type} {s : Finset ι} {f : ι → Un}
    (h : ∀ i ∈ s, Fits (f i) n b) : Fits (∑ i ∈ s, f i) n (s.card*b) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; apply Fits.zero
  | @insert i s hi ih =>
    rw [sum_insert hi,card_insert_of_notMem hi,add_mul,one_mul,add_comm (s.card*b)]
    simpa only [max_self] using
      (h i (mem_insert_self ..)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem Grid.mul (hp : Grid p n m a) (hq : Grid q k l b) :
    Grid (p*q) (n+k-1) (m+l-1) ((m+l)*((n+k)*a*b)) := by
  have stop (i : ℕ) (hi : m+l-1 ≤ i) : (p*q).coeff i = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have h := Finset.mem_antidiagonal.mp huv
    change u+v = i at h
    change p.coeff u * q.coeff v = 0
    rcases le_or_gt m u with hu|hu
    · rw [hp.stop _ hu,zero_mul]
    rw [hq.stop _ (by omega),mul_zero]
  refine ⟨stop,?_⟩
  intro i
  rcases le_or_gt (m+l-1) i with hi|hi
  · rw [stop i hi]
    apply Fits.zero
  rw [coeff_mul]
  refine (Fits.sum (s := antidiagonal i)
    (f := fun j => p.coeff j.1 * q.coeff j.2)
    (fun j _ => (hp.cap _).mul (hq.cap _))).weaken le_rfl ?_
  rw [Finset.Nat.card_antidiagonal]
  exact Nat.mul_le_mul_right _ (by omega)

theorem Fits.smul {t : ℕ} {v : Un} (h : Fits v n b) :
    Fits (v * (t : Un)) n (t*b) := by
  rw [← C_eq_natCast]
  constructor
  · intro i hi
    rw [coeff_mul_C,h.stop _ hi,zero_mul]
  · intro i
    rw [coeff_mul_C,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (t:ℤ)),
      Nat.cast_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (h.cap _) (by positivity)

theorem Grid.deriv (h : Grid p n m b) :
    Grid (derivative p) n (m-1) (m*b) := by
  have stop (i : ℕ) (hi : m-1 ≤ i) : (derivative p).coeff i = 0 := by
    rw [coeff_derivative,h.stop _ (by omega),zero_mul]
  refine ⟨stop,?_⟩
  intro i
  rcases le_or_gt (m-1) i with hi|hi
  · rw [stop i hi]
    apply Fits.zero
  rw [coeff_derivative,← Nat.cast_succ]
  exact ((h.cap _).smul (t := i+1)).weaken le_rfl (Nat.mul_le_mul_right _ (by omega))

theorem Grid.estimate (h : Grid p n m b) {x y : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y p| ≤ (m:ℝ)*(n*b) := by
  induction m generalizing p with
  | zero => simp [h.empty]
  | succ m ih =>
    have hv := ih h.tail
    have hl := mul_le_mul hy hv (abs_nonneg _) zero_le_one
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,value_X,value_C,Nat.cast_succ,add_mul,one_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ ((h.cap 0).estimate hx))
    rwa [abs_mul,← one_mul ((m:ℝ)*(n*b))]

theorem Grid.smallZero (h : Grid p n m a) (hB : 1 < B)
    (ha : a < B) (he : stamp B n p = 0) : p = 0 := by
  have hc : Fits (p.map (atInt B)) m (a*ones B n) := by
    constructor
    · intro i hi
      rw [coeff_map,h.stop _ hi,map_zero]
    · intro i
      rw [coeff_map,Nat.cast_mul]
      exact (h.cap i).int_bound hB
  have ht := hc.smallZero (block_lt hB ha n) (by
    change eval (↑(B^n):ℤ) (p.map (atInt B)) = 0
    rw [← eval₂_eq_eval_map]
    exact he)
  ext i : 1
  apply (h.cap i).smallZero ha
  rw [← coeff_map, ht,coeff_zero]

theorem Grid.unique (hp : Grid p n m a) (hq : Grid q n l b) (hB : 1 < B)
    (hb : a+b < B) (he : stamp B n p = stamp B n q) : p = q := by
  apply sub_eq_zero.mp
  apply (show Grid (p-q) n (max m l) (a+b) by simpa using hp.sub hq).smallZero hB hb
  rw [map_sub,he,sub_self]

end HawkingRadiation.Pack
