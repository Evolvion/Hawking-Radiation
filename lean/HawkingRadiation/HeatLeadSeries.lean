import HawkingRadiation.HeatResolvent
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Constructing the interpolating solutions

The two Volterra series start at the outer end of the interval. Each
term is nonnegative, with uniform factorial bounds on the parameter
rectangle. No existence or parameter-dependence theorem for an abstract
boundary-value problem is required.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat

namespace Volterra

abbrev Coeff := ℝ → ℝ → ℝ

def term (b A B : ℝ) (P Q : Coeff) : ℕ → Coeff
  | 0 => fun _ _ => A
  | n+1 => fun θ r => ∫ t in r..b, P θ t * term b B A Q P n θ t

def sol (b A B : ℝ) (P Q : Coeff) (θ r : ℝ) := ∑' n, term b A B P Q n θ r

def rect (a b : ℝ) := Icc (0:ℝ) 1 ×ˢ Icc a b

variable {a b A B C D θ r : ℝ} {P Q : Coeff}

theorem term_continuous (hP : Continuous (Function.uncurry P))
    (hQ : Continuous (Function.uncurry Q)) (n : ℕ) :
    Continuous (Function.uncurry (term b A B P Q n)) := by
  induction n generalizing A B P Q with
  | zero => exact continuous_const
  | succ n ih =>
    have hc := hP.mul (ih (A := B) (B := A) hQ hP)
    have hi := intervalIntegral.continuous_parametric_primitive_of_continuous
      (μ := volume) (a₀ := b) (f := fun θ r => P θ r * term b B A Q P n θ r) hc
    simpa only [Function.uncurry, term, intervalIntegral.integral_symm (a := b)] using! hi.neg

/-- Two uniform coefficient bounds, including the terminal data. -/
structure Bounds (a b A B C D : ℝ) (P Q : Coeff) : Prop where
  cp : Continuous (Function.uncurry P)
  cq : Continuous (Function.uncurry Q)
  p : ∀ θ ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc a b, P θ r ∈ Icc (0:ℝ) D
  q : ∀ θ ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc a b, Q θ r ∈ Icc (0:ℝ) D
  base : A ∈ Ioc (0:ℝ) C
  other : B ∈ Ioc (0:ℝ) C
  pos : 0 ≤ D

namespace Bounds

variable (h : Bounds a b A B C D P Q)

include h

theorem swap : Bounds a b B A C D Q P := ⟨h.cq,h.cp,h.q,h.p,h.other,h.base,h.pos⟩

theorem estimate (n : ℕ) (ht : θ ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc a b) :
    term b A B P Q n θ r ∈ Icc 0 (C * ((D*(b-r))^n / (n.factorial:ℝ))) := by
  induction n generalizing A B P Q r with
  | zero =>
    simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
    exact ⟨h.base.1.le,h.base.2⟩
  | succ n ih =>
    have he (s : ℝ) (hs : s ∈ Icc r b) :
        P θ s * term b B A Q P n θ s ∈ Icc 0
          ((C*D^(n+1)/(n.factorial:ℝ)) * (b-s)^n) := by
      have hs' := Icc_subset_Icc_left hr.1 hs
      have ht' := ih h.swap hs'
      have hp := h.p θ ht s hs'
      refine ⟨mul_nonneg hp.1 ht'.1,?_⟩
      refine (mul_le_mul hp.2 ht'.2 ht'.1 h.pos).trans_eq ?_
      rw [mul_pow,pow_succ]
      ring
    rw [term]
    refine ⟨intervalIntegral.integral_nonneg hr.2 (fun s hs => (he s hs).1),?_⟩
    have hc : Continuous (fun s => P θ s * term b B A Q P n θ s) :=
      (h.cp.uncurry_left θ).mul ((term_continuous h.cq h.cp n).uncurry_left θ)
    have hd : Continuous (fun s => (C*D^(n+1)/(n.factorial:ℝ)) * (b-s)^n) := by fun_prop
    refine (intervalIntegral.integral_mono_on hr.2 (hc.intervalIntegrable _ _)
      (hd.intervalIntegrable _ _) (fun s hs => (he s hs).2)).trans_eq ?_
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^n) b,integral_pow,
      sub_self,zero_pow (by omega : n+1 ≠ 0),sub_zero,Nat.factorial_succ]
    push_cast
    rw [mul_pow]
    field_simp

theorem bound (n : ℕ) (ht : θ ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc a b) :
    ‖term b A B P Q n θ r‖ ≤ C * ((D*(b-a))^n / (n.factorial:ℝ)) := by
  have he := h.estimate n ht hr
  rw [norm_of_nonneg he.1]
  refine he.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_
    (by positivity)) (h.base.1.le.trans h.base.2))
  exact pow_le_pow_left₀ (mul_nonneg h.pos (sub_nonneg.mpr hr.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 b) h.pos) n

theorem summable (ht : θ ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc a b) :
    Summable (fun n => term b A B P Q n θ r) :=
  .of_norm_bounded ((Real.summable_pow_div_factorial (D*(b-a))).mul_left C)
    (fun n => h.bound n ht hr)

theorem sol_pos (ht : θ ∈ Icc (0:ℝ) 1) (hr : r ∈ Icc a b) :
    0 < sol b A B P Q θ r :=
  (h.summable ht hr).tsum_pos (fun n => (h.estimate n ht hr).1) 0 h.base.1

theorem sol_continuous : ContinuousOn (Function.uncurry (sol b A B P Q)) (rect a b) :=
  continuousOn_tsum (f := fun n => Function.uncurry (term b A B P Q n))
    (fun n => (term_continuous h.cp h.cq n).continuousOn)
    ((Real.summable_pow_div_factorial (D*(b-a))).mul_left C) (fun n _ hp => h.bound n hp.1 hp.2)


theorem terminal (ht : θ ∈ Icc (0:ℝ) 1) (hab : a ≤ b) :
    sol b A B P Q θ b = A := by
  unfold sol
  rw [(h.summable ht (right_mem_Icc.mpr hab)).tsum_eq_zero_add]
  simp [term]

theorem derivative (ht : θ ∈ Icc (0:ℝ) 1) (hr : r ∈ Ioo a b) :
    HasDerivAt (sol b A B P Q θ) (-(P θ r * sol b B A Q P θ r)) r := by
  let f := fun n s => term b A B P Q (n+1) θ s
  let d := fun n s => -(P θ s * term b B A Q P n θ s)
  have hd (n : ℕ) (s : ℝ) (_ : s ∈ Ioo a b) : HasDerivAt (f n) (d n s) s := by
    have hc : Continuous (fun t => P θ t * term b B A Q P n θ t) :=
      (h.cp.uncurry_left θ).mul ((term_continuous h.cq h.cp n).uncurry_left θ)
    exact intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable s b)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
  have hb (n : ℕ) (s : ℝ) (hs : s ∈ Ioo a b) :
      ‖d n s‖ ≤ D * (C * ((D*(b-a))^n / (n.factorial:ℝ))) := by
    have hs' := Ioo_subset_Icc_self hs
    have hp := h.p θ ht s hs'
    unfold d
    rw [norm_neg,norm_mul,norm_of_nonneg hp.1]
    exact mul_le_mul hp.2 (h.swap.bound n ht hs') (norm_nonneg _) h.pos
  have hf : Summable (fun n => f n r) :=
    (summable_nat_add_iff 1).mpr (h.summable ht (Ioo_subset_Icc_self hr))
  have hs := hasDerivAt_tsum_of_isPreconnected
    (((Real.summable_pow_div_factorial (D*(b-a))).mul_left C).mul_left D) isOpen_Ioo
    isPreconnected_Ioo hd hb hr hf hr
  have he : (∑' n, d n r) = -(P θ r * sol b B A Q P θ r) := by
    unfold d sol
    rw [tsum_neg,tsum_mul_left]
  rw [he] at hs
  apply (hs.const_add A).congr_of_eventuallyEq
  filter_upwards [Icc_mem_nhds hr.1 hr.2] with s hI
  exact (h.summable ht hI).tsum_eq_zero_add

end Bounds

theorem exists_bounds (ha : 0 < A) (hb : 0 < B) (hP : Continuous (Function.uncurry P))
    (hQ : Continuous (Function.uncurry Q))
    (hp : ∀ θ ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc a b, 0 ≤ P θ r)
    (hq : ∀ θ ∈ Icc (0:ℝ) 1, ∀ r ∈ Icc a b, 0 ≤ Q θ r) :
    ∃ C D, Bounds a b A B C D P Q := by
  have hc : IsCompact (rect a b) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨D₁,h₁⟩ := hc.exists_bound_of_continuousOn hP.continuousOn
  obtain ⟨D₂,h₂⟩ := hc.exists_bound_of_continuousOn hQ.continuousOn
  refine ⟨max A B,max 0 (max D₁ D₂),hP,hQ,?_,?_,⟨ha,le_max_left _ _⟩,
    ⟨hb,le_max_right _ _⟩,le_max_left _ _⟩
  · intro θ ht r hr
    exact ⟨hp θ ht r hr, (le_abs_self _).trans ((h₁ (θ,r) ⟨ht,hr⟩).trans
      ((le_max_left _ D₂).trans (le_max_right _ _)))⟩
  · intro θ ht r hr
    exact ⟨hq θ ht r hr, (le_abs_self _).trans ((h₂ (θ,r) ⟨ht,hr⟩).trans
      ((le_max_right D₁ _).trans (le_max_right _ _)))⟩

end Volterra

end HawkingRadiation.Heat
