import HawkingRadiation.WaveCertBin

/-! # Packed core curves and removal of the regular singular point -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

/-- Division by the radial variable after subtracting the constant row. -/
def shifted (n : ℕ) (c : Curve) := (c.full-c.first)/stride n

variable {n : ℕ} {c : Curve} {p : Bi} {x y : ℝ}

theorem Tight.shifted_code (h : Tight c n p) :
    stamp base (n+1) p.divX = shifted n c := by
  have he := congrArg (stamp base (n+1)) (X_mul_divX_add p)
  rw [map_add,map_mul,stamp_X,stamp_C,h.full,h.first] at he
  have hs : stride n ≠ 0 := by
    have hu : 0 < base := zero_lt_one.trans (radix_gt bits_pos)
    unfold stride
    positivity
  change stride n * stamp base (n+1) p.divX + c.first = c.full at he
  rw [shifted,← he,add_sub_cancel_right,Int.mul_ediv_cancel_left _ hs]

theorem Tight.shifted_cell (h : Tight c n p) (x y : ℝ) :
    Cell n x y (shifted n c) (value x y p.divX/unit) :=
  ⟨p.divX,h.fits.tail.weaken le_rfl (by decide) le_rfl,h.shifted_code,rfl⟩

theorem Tight.shifted_bound (h : Tight c n p) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : |value x y p.divX/unit| ≤ 10^9 :=
  small_value (h.bound.tail.weaken le_rfl (by decide) (by decide +kernel)) hn hx hy

def cut (p : Pack.Field) : Pack.Field := ⟨p.a.divX,p.b.divX,p.c.divX,p.d.divX⟩

theorem cut_value (p : Bi) (x y : ℝ) :
    value x y p/unit = value x 0 p/unit + y*(value x y p.divX/unit) := by
  have he := congrArg (value x y) (X_mul_divX_add p)
  rw [map_add,map_mul,value_X,value_C] at he
  rw [value_zero,← he,add_div,mul_div_assoc,add_comm]

theorem cut_eq (P : Pack.Field) (x y : ℝ) :
    P.val x y = P.val x 0 + y • (cut P).val x y := by
  ext1 <;> apply Complex.ext <;> simp only [Pack.Field.val,cut,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul] <;> apply cut_value

structure Thin (p : Pack.Path) (n : ℕ) (P : Pack.Field) : Prop where
  a : Tight p.a n P.a
  b : Tight p.b n P.b
  c : Tight p.c n P.c
  d : Tight p.d n P.d

def thin (p : Pack.Path) (n : ℕ) : Bool :=
  p.ok && compact n 16 p.a.full && compact n 16 p.b.full &&
    compact n 16 p.c.full && compact n 16 p.d.full

variable {w : Pack.Path} {P : Pack.Field}

theorem thin_rep {rows : List State} (hl : rows.length ≤ 128) (h : thin (path n rows) n) :
    ∃ U, Thin (path n rows) n U := by
  simp only [thin,Bool.and_eq_true] at h
  obtain ⟨U,hU⟩ := path_rep hl h.1.1.1.1
  exact ⟨U,tighten hU.a h.1.1.1.2,tighten hU.b h.1.1.2,tighten hU.c h.1.2,tighten hU.d h.2⟩

theorem Thin.path (h : Thin w n P) : w.Rep n P :=
  ⟨h.a.toRep,h.b.toRep,h.c.toRep,h.d.toRep⟩

theorem Thin.zero (n : ℕ) : Thin Pack.Path.zero n Pack.Field.zero :=
  ⟨Tight.zero _,Tight.zero _,Tight.zero _,Tight.zero _⟩


theorem Thin.bounded (h : Thin w n P) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : N (P.val x y) ≤ 4*10^9 :=
  (N_components _).trans ((add_le_add
    (add_le_add (h.a.bounded hn hx hy) (h.b.bounded hn hx hy))
    (add_le_add (h.c.bounded hn hx hy) (h.d.bounded hn hx hy))).trans_eq (by ring))

theorem Thin.derivBound (h : Thin w n P) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : N (P.diff.val x y) ≤ 4*10^9 :=
  (N_components _).trans ((add_le_add
    (add_le_add (h.a.derivBound hn hx hy) (h.b.derivBound hn hx hy))
    (add_le_add (h.c.derivBound hn hx hy) (h.d.derivBound hn hx hy))).trans_eq (by ring))

theorem Thin.cutBound (h : Thin w n P) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : N ((cut P).val x y) ≤ 4*10^9 :=
  (N_components _).trans ((add_le_add
    (add_le_add (h.a.shifted_bound hn hx hy) (h.b.shifted_bound hn hx hy))
    (add_le_add (h.c.shifted_bound hn hx hy) (h.d.shifted_bound hn hx hy))).trans_eq (by ring))

end HawkingRadiation.WaveCert
