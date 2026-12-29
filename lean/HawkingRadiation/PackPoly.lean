import HawkingRadiation.PackWord

/-! # Kernel-checkable signed polynomial boxes -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

abbrev Un := Polynomial ℤ
abbrev Bi := Polynomial Un

def atInt (B : ℕ) : Un →+* ℤ := evalRingHom ↑B
def atReal (x : ℝ) : Un →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) x

@[simp] theorem atInt_C (B : ℕ) (a : ℤ) : atInt B (C a) = a := eval_C
@[simp] theorem atInt_X (B : ℕ) : atInt B X = B := eval_X
@[simp] theorem atReal_C (x : ℝ) (a : ℤ) : atReal x (C a) = a := eval₂_C _ _
@[simp] theorem atReal_X (x : ℝ) : atReal x X = x := eval₂_X _ _

structure Fits (p : Un) (n b : ℕ) : Prop where
  stop : ∀ i, n ≤ i → p.coeff i = 0
  cap : ∀ i, |p.coeff i| ≤ (b:ℤ)

variable {B a b n m k : ℕ} {p q : Un}

theorem Fits.zero (n b) : Fits 0 n b := ⟨by simp, by simp⟩

theorem Fits.const {v : ℤ} (hb : |v| ≤ (b:ℤ)) : Fits (C v) 1 b := by
  constructor
  · intro i hi
    rw [coeff_C,ite_eq_right (Nat.ne_of_gt hi)]
  · intro i
    rw [coeff_C]
    split <;> simp [hb]

theorem Fits.weaken (h : Fits p n a) (hn : n ≤ m) (ha : a ≤ b) : Fits p m b :=
  ⟨fun i hi => h.stop i (hn.trans hi), fun i => (h.cap i).trans (Int.ofNat_le.mpr ha)⟩

theorem Fits.empty (h : Fits p 0 b) : p = 0 := by
  ext i
  rw [h.stop i (Nat.zero_le _), coeff_zero]

theorem Fits.tail (h : Fits p (n+1) b) : Fits p.divX n b := by
  constructor
  · intro i hi
    rw [coeff_divX, h.stop _ (by omega)]
  · intro i
    rw [coeff_divX]
    exact h.cap _

theorem Fits.cons (h : Fits p n b) {v : ℤ} (hv : |v| ≤ (b:ℤ)) :
    Fits (X*p+C v) (n+1) b := by
  constructor
  · rintro (_|i) hi
    · omega
    · rw [coeff_add,coeff_X_mul,h.stop i (by omega),coeff_C_succ,add_zero]
  · rintro (_|i)
    · simpa using hv
    · simpa only [coeff_add,coeff_X_mul,coeff_C_succ,add_zero] using h.cap i

theorem Fits.add (hp : Fits p n a) (hq : Fits q m b) : Fits (p+q) (max n m) (a+b) := by
  constructor
  · intro i hi
    rw [coeff_add,hp.stop _ (by omega),hq.stop _ (by omega),add_zero]
  · intro i
    rw [coeff_add,Nat.cast_add]
    exact (abs_add_le ..).trans (add_le_add (hp.cap i) (hq.cap i))

theorem Fits.neg (hp : Fits p n a) : Fits (-p) n a := by
  constructor
  · intro i hi
    simp [hp.stop i hi]
  · simpa using hp.cap

theorem Fits.sub (hp : Fits p n a) (hq : Fits q m b) : Fits (p-q) (max n m) (a+b) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

theorem Fits.mul (hp : Fits p n a) (hq : Fits q m b) :
    Fits (p*q) (n+m-1) ((n+m)*a*b) := by
  have stop (i : ℕ) (hi : n+m-1 ≤ i) : (p*q).coeff i = 0 := by
    rw [coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨u,v⟩ huv
    have h := Finset.mem_antidiagonal.mp huv
    change u+v = i at h
    change p.coeff u * q.coeff v = 0
    rcases le_or_gt n u with hu|hu
    · rw [hp.stop _ hu,zero_mul]
    rw [hq.stop _ (by omega),mul_zero]
  refine ⟨stop,?_⟩
  intro i
  rcases le_or_gt (n+m-1) i with hi|hi
  · rw [stop i hi,abs_zero]; positivity
  rw [coeff_mul]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum
    (g := fun _ => (a:ℤ)*b) (fun j _ => ?_)).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp.cap _) (hq.cap _) (abs_nonneg _) (by positivity)
  rw [sum_const,nsmul_eq_mul,Finset.Nat.card_antidiagonal]
  push_cast
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by omega)
    (by positivity)) (by positivity)

theorem Fits.deriv (h : Fits p n b) : Fits (derivative p) (n-1) (n*b) := by
  have stop (i : ℕ) (hi : n-1 ≤ i) : (derivative p).coeff i = 0 := by
    rw [coeff_derivative,h.stop _ (by omega),zero_mul]
  refine ⟨stop,?_⟩
  intro i
  rcases le_or_gt (n-1) i with hi|hi
  · rw [stop i hi,abs_zero]; positivity
  rw [coeff_derivative,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (i:ℤ)+1),
    mul_comm,Nat.cast_mul]
  exact mul_le_mul (by omega) (h.cap _) (abs_nonneg _) (by positivity)

theorem Fits.estimate (h : Fits p n b) {x : ℝ} (hx : |x| ≤ 1) :
    |atReal x p| ≤ (n:ℝ)*b := by
  induction n generalizing p with
  | zero => simp [h.empty]
  | succ n ih =>
    have hv := ih h.tail
    have hc : |(p.coeff 0 : ℝ)| ≤ b := by exact_mod_cast h.cap 0
    have hl := mul_le_mul hx hv (abs_nonneg _) zero_le_one
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,atReal_X,atReal_C,Nat.cast_succ,add_mul,one_mul]
    refine (abs_add_le ..).trans (add_le_add ?_ hc)
    rwa [abs_mul,← one_mul ((n:ℝ)*b)]

theorem Fits.int_bound (h : Fits p n b) (hb : 1 < B) :
    |atInt B p| ≤ (b:ℤ)*ones B n := by
  induction n generalizing p with
  | zero => simp [h.empty]
  | succ n ih =>
    conv_lhs => rw [← X_mul_divX_add p]
    rw [map_add,map_mul,atInt_X,atInt_C,ones_succ hb]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ B)]
    refine (add_le_add (mul_le_mul_of_nonneg_left (ih h.tail)
      (by positivity : (0:ℤ) ≤ B)) (h.cap _)).trans_eq ?_
    push_cast
    ring

theorem Fits.smallZero (h : Fits p n a) (ha : a < B) (he : atInt B p = 0) : p = 0 := by
  induction n generalizing p with
  | zero => exact h.empty
  | succ n ih =>
    have hd : (B:ℤ)*atInt B p.divX + p.coeff 0 = 0 := by
      simpa only [map_add,map_mul,atInt_X,atInt_C] using
        (congrArg (atInt B) (X_mul_divX_add p)).trans he
    have hh := abs_le.mp (h.cap 0)
    have ht : atInt B p.divX = 0 := by
      rcases lt_trichotomy (atInt B p.divX) 0 with hl|hl|hl
      · have : (B:ℤ)*atInt B p.divX ≤ (B:ℤ)*(-1) :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        omega
      · exact hl
      have : (B:ℤ)*1 ≤ (B:ℤ)*atInt B p.divX :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      omega
    rw [ht,mul_zero,zero_add] at hd
    exact (X_mul_divX_add p).symm.trans (by rw [ih h.tail ht,hd,map_zero,mul_zero,add_zero])

theorem Fits.unique (hp : Fits p n a) (hq : Fits q m b) (hb : a+b < B)
    (he : atInt B p = atInt B q) : p = q :=
  sub_eq_zero.mp ((hp.sub hq).smallZero hb (by rw [map_sub,he,sub_self]))

end HawkingRadiation.Pack
