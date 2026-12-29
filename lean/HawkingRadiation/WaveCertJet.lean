import HawkingRadiation.WaveCertPacked

/-! # Two derivatives and the far endpoint of a packed polynomial -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

structure Jet where
  poly : Curve
  speed : Curve

def Jet.blank : Jet := ⟨.init,.init⟩

def jet (n : ℕ) (rows : List ℤ) : Jet :=
  ⟨along n rows, along n (rows.tail.mapIdx fun i z => ((i+1:ℕ):ℤ)*z)⟩

def Jet.check (j : Jet) (n m : ℕ) :=
  j.poly.ok && compact n m j.poly.full && j.speed.ok && j.speed.full == j.poly.diff

structure Jet.Rep (j : Jet) (n : ℕ) (p : Bi) : Prop where
  tight : Tight j.poly n p
  speed : j.speed.Rep n 128 (derivative p)

variable {j : Jet} {n m : ℕ} {p q : Bi} {x y : ℝ}

theorem certify_jet {v : List ℤ} (hl : v.length ≤ 128)
    (h : (jet n v).check n m) : ∃ p, (jet n v).Rep n p := by
  simp only [Jet.check,jet,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨p,hp⟩ := along_rep h.1.1.1
  obtain ⟨q,hq⟩ := along_rep h.1.2
  have ht := tighten (hp.pad hl) h.1.1.2
  have he : q = derivative p := by
    refine (hq.fits.weaken (Nat.le_succ n) le_rfl le_rfl).unique
      (ht.bound.deriv.weaken (Nat.le_succ n) le_rfl le_rfl) (radix_gt bits_pos)
      (by decide +kernel) ?_
    exact hq.full.trans (h.2.trans ht.diff.symm)
  subst q
  exact ⟨p,ht,hq.pad (by simp only [List.length_mapIdx,List.length_tail]; omega)⟩

theorem Jet.blank_rep (n : ℕ) : Jet.blank.Rep n 0 :=
  ⟨Tight.zero _,by rw [map_zero]; exact (Curve.init_rep n).pad (by decide)⟩

theorem Jet.Rep.accel (h : j.Rep n p) (x y : ℝ) :
    Cell n x y j.speed.diff (value x y (derivative (derivative p))/unit) :=
  ⟨_,h.tight.bound.deriv.deriv.weaken le_rfl (by decide) (by decide +kernel),h.speed.diff,rfl⟩

theorem Jet.Rep.lastSpeed (h : j.Rep n p) (x y : ℝ) :
    Cell n x y j.speed.last (value x 1 (derivative p)/unit) := by
  refine ⟨C ((derivative p).eval 1), (Grid.const h.tight.bound.deriv.eval_one).weaken le_rfl
    (by decide) (by decide +kernel),?_,?_⟩
  · rw [stamp_C,h.speed.last]
  rw [value_C,value_one]

/-- Bundle a pair of real polynomial witnesses as one complex trial. -/
structure Pair where
  re : Bi
  im : Bi

def Pair.zero : Pair := ⟨0,0⟩

def Pair.val (p : Pair) (x y : ℝ) : ℂ :=
  ⟨value x y p.re/unit, value x y p.im/unit⟩

def Pair.diff (p : Pair) : Pair := ⟨derivative p.re,derivative p.im⟩

theorem Pair.hasDeriv (p : Pair) (x y : ℝ) :
    HasDerivAt (p.val x) (p.diff.val x y) y := field_side ..

theorem Pair.differentiable (p : Pair) (x : ℝ) : Differentiable ℝ (p.val x) :=
  fun y => (p.hasDeriv x y).differentiableAt

theorem Pair.deriv_val (p : Pair) (x : ℝ) : deriv (p.val x) = p.diff.val x :=
  funext fun y => (p.hasDeriv x y).deriv

@[simp] theorem Pair.zero_val (x : ℝ) : Pair.zero.val x = 0 := by
  ext
  simp [Pair.val,Pair.zero]
  rfl


structure Trace where
  re : Jet
  im : Jet

def Trace.blank : Trace := ⟨.blank,.blank⟩

def issue (n : ℕ) (rows : List (ℤ × ℤ)) : Trace :=
  ⟨jet n (rows.map Prod.fst),jet n (rows.map Prod.snd)⟩

def Trace.check (j : Trace) (n m : ℕ) (a : ℤ) : Bool :=
  j.re.check n m && j.im.check n m && j.re.poly.first == a && j.im.poly.first == 0

structure Trace.Rep (j : Trace) (n : ℕ) (p : Pair) : Prop where
  re : j.re.Rep n p.re
  im : j.im.Rep n p.im

theorem Trace.blank_rep (n : ℕ) : Trace.blank.Rep n Pair.zero :=
  ⟨Jet.blank_rep n,Jet.blank_rep n⟩

theorem trace_rep {rows : List (ℤ × ℤ)} {a : ℤ} {s : ℝ} (hl : rows.length ≤ 128)
    (h : (issue n rows).check n m a) (ha : Entry a n x s) :
    ∃ p, (issue n rows).Rep n p ∧ p.val x 0 = (s:ℂ) := by
  simp only [Trace.check,issue,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨p,hp⟩ := certify_jet (by simpa using hl : (rows.map Prod.fst).length ≤ 128) h.1.1.1
  obtain ⟨q,hq⟩ := certify_jet (by simpa using hl : (rows.map Prod.snd).length ≤ 128) h.1.1.2
  refine ⟨⟨p,q⟩,⟨hp,hq⟩,Complex.ext ?_ ?_⟩
  · exact (hp.tight.atFirst x).unique (h.1.2.symm ▸ ha : Entry _ n x s)
  · exact (hq.tight.atFirst x).unique (h.2.symm ▸ Entry.zero n x : Entry _ n x 0)

theorem one_entry (hn : 0 < n) (x : ℝ) : Entry unit n x 1 :=
  ⟨C (unit:ℤ), (Fits.const (by decide +kernel : |(unit:ℤ)| ≤ (limit:ℤ))).weaken hn le_rfl,
    atInt_C ..,by rw [atReal_C,Int.cast_natCast,div_self (ne_of_gt unit_pos)]⟩

end HawkingRadiation.WaveCert
