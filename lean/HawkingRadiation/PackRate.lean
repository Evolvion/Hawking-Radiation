import HawkingRadiation.PackCurve

/-! # Data for a polynomial approximation to a real wave operator -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

/-- The trial equation is A V' = B J V - C D V + F J U. Here A,B,C,F
are at most affine in the normalized frequency. The fourth term is
used for the first variation; it is zero for an ordinary wave. -/
structure Rate where
  lead : ℤ
  turn : ℤ
  damp : ℤ
  force : ℤ

/-- Each field of a Rate is the packed evaluation of a two-variable
integer polynomial. All four fields may share any common factor. -/
structure Rate.Data (p : Rate) (n : ℕ) (A B C F : Bi) : Prop where
  ha : Grid A 2 96 limit
  hb : Grid B 2 96 limit
  hc : Grid C 2 96 limit
  hf : Grid F 2 96 limit
  ea : stamp base (n+1) A = p.lead
  eb : stamp base (n+1) B = p.turn
  ec : stamp base (n+1) C = p.damp
  ef : stamp base (n+1) F = p.force

def rateError : ℝ := 1/10^24

/-- Exact, signed rates in the forward panel variable y in [0,1].
The physical damping coefficient in the equation is minus δ. -/
structure Accurate (x : ℝ) (A B C F : Bi) (ρ δ σ : ℝ → ℝ) : Prop where
  leading : ∀ y ∈ Set.Icc (0:ℝ) 1, (unit:ℝ)/16 ≤ value x y A
  turn : ∀ y ∈ Set.Icc (0:ℝ) 1, |value x y B / value x y A - ρ y| ≤ rateError
  damp : ∀ y ∈ Set.Icc (0:ℝ) 1, |value x y C / value x y A - δ y| ≤ rateError
  force : ∀ y ∈ Set.Icc (0:ℝ) 1, |value x y F / value x y A - σ y| ≤ rateError

def Rate.Valid (p : Rate) (n : ℕ) (x : ℝ) (ρ δ σ : ℝ → ℝ) : Prop :=
  ∃ A B C F : Bi, p.Data n A B C F ∧ Accurate x A B C F ρ δ σ

variable {p : Rate} {n : ℕ} {x : ℝ} {A B C F : Bi} {ρ δ σ : ℝ → ℝ}

def Rate.basic (p : Rate) : Rate := { p with force := 0 }

theorem Rate.Data.basic (h : p.Data n A B C F) : p.basic.Data n A B C 0 :=
  ⟨h.ha,h.hb,h.hc,Grid.zero _ _ _,h.ea,h.eb,h.ec,map_zero _⟩

theorem Accurate.basic (h : Accurate x A B C F ρ δ σ) : Accurate x A B C 0 ρ δ 0 := by
  refine ⟨h.leading,h.turn,h.damp,?_⟩
  intro y _
  simp [rateError]

theorem Rate.Valid.basic (h : p.Valid n x ρ δ σ) : p.basic.Valid n x ρ δ 0 := by
  obtain ⟨a,b,c,f,hr,ht⟩ := h
  exact ⟨a,b,c,0,hr.basic,ht.basic⟩

def rowCode (a b : ℤ) := a + base*b

/-- Natural order of coefficients is increasing radial power.
The first number of each pair is constant, the second multiplies x. -/
def rateCode (n : ℕ) : List (ℤ × ℤ) → ℤ
  | [] => 0
  | (a,b)::v => rowCode a b + stride n * rateCode n v

def rateEval (x y : ℝ) : List (ℤ × ℤ) → ℝ
  | [] => 0
  | (a,b)::v => (a + x*b) + y*rateEval x y v

def rateFit (v : List (ℤ × ℤ)) : Bool :=
  v.length ≤ 96 && v.all (fun e => e.1.natAbs ≤ limit && e.2.natAbs ≤ limit)

theorem rateCode_rep {v : List (ℤ × ℤ)} (hv : rateFit v) (n : ℕ) :
    ∃ p : Bi, Grid p 2 96 limit ∧ stamp base (n+1) p = rateCode n v ∧
      ∀ x y, value x y p = rateEval x y v := by
  suffices hh : ∃ p : Bi, Grid p 2 v.length limit ∧ stamp base (n+1) p = rateCode n v ∧
      ∀ x y, value x y p = rateEval x y v by
    obtain ⟨r,hr,he,h⟩ := hh
    exact ⟨r,hr.weaken le_rfl (of_decide_eq_true (Bool.and_eq_true_iff.mp hv).1) le_rfl,he,h⟩
  induction v with
  | nil => exact ⟨0,Grid.zero _ _ _,by simp [rateCode],by simp [rateEval]⟩
  | cons e v ih =>
    obtain ⟨a,b⟩ := e
    simp only [rateFit,List.length_cons,Bool.and_eq_true,decide_eq_true_eq,List.all_cons] at hv
    obtain ⟨p,hp,he,h⟩ := ih (by simp only [rateFit,Bool.and_eq_true,decide_eq_true_eq]
                                 exact ⟨by omega,hv.2.2⟩)
    have ha : |a| ≤ (limit:ℤ) := by rw [← Int.natCast_natAbs]; omega
    have hb : |b| ≤ (limit:ℤ) := by rw [← Int.natCast_natAbs]; omega
    refine ⟨X*p+Polynomial.C (X*Polynomial.C b+Polynomial.C a),
      hp.cons ((Fits.const hb).cons ha),?_,?_⟩
    · simp only [map_add,map_mul,stamp_C,stamp_X,atInt_C,atInt_X,he,rateCode,rowCode,stride]
      ring
    intro x y
    simp only [map_add,map_mul,value_C,value_X,atReal_C,atReal_X,h,rateEval]
    ring

end HawkingRadiation.Pack
