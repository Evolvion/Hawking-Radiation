import HawkingRadiation.PackResidual

/-! # Complex states and their simultaneous polynomial residuals -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open WaveCert

structure Path where
  a : Curve
  b : Curve
  c : Curve
  d : Curve

structure Field where
  a : Bi
  b : Bi
  c : Bi
  d : Bi

def path (n : ℕ) (rows : List State) : Path :=
  ⟨along n (rows.map State.a),
    along n (rows.map State.b),
    along n (rows.map State.c),
    along n (rows.map State.d)⟩

def Path.first (p : Path) : State := ⟨p.a.first,p.b.first,p.c.first,p.d.first⟩
def Path.last (p : Path) : State := ⟨p.a.last,p.b.last,p.c.last,p.d.last⟩
def Path.ok (p : Path) := p.a.ok && p.b.ok && p.c.ok && p.d.ok

def Path.zero : Path := ⟨.init,.init,.init,.init⟩
def Field.zero : Field := ⟨0,0,0,0⟩

def Path.check (p : Path) (n : ℕ) (r : Rate) (v : Path) : Bool :=
  component n r.lead r.turn 0 r.force p.a p.c v.c &&
  component n r.lead r.turn 0 r.force p.b p.d v.d &&
  component n r.lead (-r.turn) r.damp (-r.force) p.c p.a v.a &&
  component n r.lead (-r.turn) r.damp (-r.force) p.d p.b v.b

structure Path.Rep (p : Path) (n : ℕ) (P : Field) : Prop where
  a : p.a.Rep n 128 P.a
  b : p.b.Rep n 128 P.b
  c : p.c.Rep n 128 P.c
  d : p.d.Rep n 128 P.d

def Field.val (p : Field) (x y : ℝ) : Vec :=
  (⟨value x y p.a/unit,value x y p.b/unit⟩,
   ⟨value x y p.c/unit,value x y p.d/unit⟩)

def Field.diff (p : Field) : Field :=
  ⟨derivative p.a,derivative p.b,derivative p.c,derivative p.d⟩

variable {n m : ℕ} {p v : Path} {P V : Field} {x y : ℝ}

theorem Curve.Rep.pad {c : Curve} {q : Bi} (h : c.Rep n m q) (hl : m ≤ 128) :
    c.Rep n 128 q :=
  ⟨h.fits.weaken le_rfl hl le_rfl,h.full,h.diff,h.first,h.last⟩

theorem path_rep {rows : List State} (hl : rows.length ≤ 128) (h : (path n rows).ok) :
    ∃ P, (path n rows).Rep n P := by
  simp only [path,Path.ok,Bool.and_eq_true] at h
  obtain ⟨a,ha⟩ := along_rep h.1.1.1
  obtain ⟨b,hb⟩ := along_rep h.1.1.2
  obtain ⟨c,hc⟩ := along_rep h.1.2
  obtain ⟨d,hd⟩ := along_rep h.2
  exact ⟨⟨a,b,c,d⟩,ha.pad (by simpa),hb.pad (by simpa),hc.pad (by simpa),hd.pad (by simpa)⟩

theorem Path.zero_rep (n : ℕ) : Path.zero.Rep n Field.zero := by
  have h := (Curve.init_rep n).pad (by decide)
  exact ⟨h,h,h,h⟩

@[simp] theorem Field.zero_val (x y : ℝ) : Field.zero.val x y = 0 := by
  ext <;> simp [Field.zero,val] <;> rfl

theorem Path.Rep.atFirst (h : p.Rep n P) (x : ℝ) :
    p.first.Valid n x (P.val x 0) :=
  ⟨h.a.atFirst x,h.b.atFirst x,h.c.atFirst x,h.d.atFirst x⟩

theorem Path.Rep.atLast (h : p.Rep n P) (hl : p.last.stored n) (x : ℝ) :
    p.last.Valid n x (P.val x 1) := by
  simp only [State.stored,Path.last,Bool.and_eq_true,beq_iff_eq] at hl
  exact ⟨h.a.atLast (by decide) hl.1.1.1 x,h.b.atLast (by decide) hl.1.1.2 x,
    h.c.atLast (by decide) hl.1.2 x,h.d.atLast (by decide) hl.2 x⟩

theorem field_side (a b : Bi) (x y : ℝ) :
    HasDerivAt (fun z => (⟨value x z a/unit,value x z b/unit⟩ : ℂ))
      (⟨value x y (derivative a)/unit,value x y (derivative b)/unit⟩ : ℂ) y := by
  have h := ((value_deriv a x y).div_const (unit:ℝ)).ofReal_comp.add
    (((value_deriv b x y).div_const (unit:ℝ)).ofReal_comp.mul_const Complex.I)
  simpa only [Pi.add_def,Function.comp_def,← Complex.mk_eq_add_mul_I] using h

theorem Field.deriv (P : Field) (x y : ℝ) :
    HasDerivAt (P.val x) (P.diff.val x y) y :=
  (field_side P.a P.b x y).prodMk (field_side P.c P.d x y)

theorem Field.cont (P : Field) (x : ℝ) : Continuous (P.val x) :=
  continuous_iff_continuousAt.mpr fun y => (P.deriv x y).continuousAt

theorem component_error {a b c f q t r : Bi}
    {A B C F : ℤ} {s v u : Curve}
    (hn : n ≤ 128)
    (ha : Grid a 2 96 limit) (hb : Grid b 2 96 limit)
    (hc : Grid c 2 96 limit) (hf : Grid f 2 96 limit)
    (ea : stamp base (n+1) a = A) (eb : stamp base (n+1) b = B)
    (ec : stamp base (n+1) c = C) (ef : stamp base (n+1) f = F)
    (hp : s.Rep n 128 q) (hq : v.Rep n 128 t) (hu : u.Rep n 128 r)
    (ht : component n A B C F s v u)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hA : (unit:ℝ)/16 ≤ value x y a) :
    |value x y (derivative q)/unit - ((value x y b/value x y a)*(value x y t/unit) -
      value x y c/value x y a*(value x y q/unit) + value x y f/value x y a*(value x y r/unit))| ≤
      16/10^19 := by
  have hs := scalar_error hn ha hb hc hf hp.fits hq.fits hu.fits (by
    simp only [map_add,map_mul,map_sub,ea,eb,ec,ef,hp.full,hp.diff,hq.full,hu.full]
    exact ht) hx hy
  have hz := unit_pos
  have hL : 0 < value x y a := lt_of_lt_of_le (by positivity) hA
  rw [show value x y (derivative q)/unit - ((value x y b/value x y a)*(value x y t/unit) -
      value x y c/value x y a*(value x y q/unit) + value x y f/value x y a*(value x y r/unit)) =
      (value x y a * value x y (derivative q) - value x y b * value x y t +
      value x y c * value x y q - value x y f * value x y r)/(value x y a * unit) by
        field_simp; ring, abs_div,abs_of_pos (by positivity : 0 < value x y a * unit),
    div_le_iff₀ (by positivity)]
  exact hs.trans (by nlinarith only [mul_le_mul_of_nonneg_right hA hz.le])

end HawkingRadiation.Pack
