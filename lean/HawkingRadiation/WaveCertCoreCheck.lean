import HawkingRadiation.WaveCertCoreBox

/-! # Polynomial residual for the regularized core operator -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

structure Gauge (R : Type) where
  lead : R
  pole : R
  turn : R
  drag : R
  force : R

structure Gauge.Rep (s : Gauge ℤ) (n : ℕ) (x y : ℝ) (r : Gauge ℝ) : Prop where
  lead : Factor n x y s.lead r.lead
  pole : Factor n x y s.pole r.pole
  turn : Factor n x y s.turn r.turn
  drag : Factor n x y s.drag r.drag
  force : Factor n x y s.force r.force

def K (u : Vec) : Vec := J u + Complex.I • u

def Gauge.residual (r : Gauge ℝ) (d u w v : Vec) : Vec :=
  r.lead • d - r.pole • K w - r.turn • J u + r.drag • D u - r.force • J v

def Gauge.check (s : Gauge ℤ) (n : ℕ) (u v : Pack.Path) : Bool :=
  let a := s.pole * shifted n u.a
  let b := s.pole * shifted n u.b
  let c := s.pole * shifted n u.c
  let d := s.pole * shifted n u.d
  smallResidual n 16 (s.lead*u.a.diff - (c-b) - s.turn*u.c.full - s.force*v.c.full) &&
  smallResidual n 16 (s.lead*u.b.diff - (d+a) - s.turn*u.d.full - s.force*v.d.full) &&
  smallResidual n 16 (s.lead*u.c.diff + (a+d) + s.turn*u.a.full +
    s.drag*u.c.full + s.force*v.a.full) &&
  smallResidual n 16 (s.lead*u.d.diff + (b-c) + s.turn*u.b.full +
    s.drag*u.d.full + s.force*v.b.full)

variable {s : Gauge ℤ} {r : Gauge ℝ} {n : ℕ} {x y : ℝ}
  {p q : Pack.Path} {P Q : Pack.Field}

theorem Gauge.Rep.error (h : s.Rep n x y r) (hp : Thin p n P) (hq : Thin q n Q)
    (hn : n ≤ 128) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hc : s.check n p q) :
    N (r.residual (P.diff.val x y) (P.val x y) ((cut P).val x y) (Q.val x y)) ≤
      2/10^16 := by
  simp only [check,Bool.and_eq_true] at hc
  have a := h.pole.mul (hp.a.shifted_cell x y) hn
  have b := h.pole.mul (hp.b.shifted_cell x y) hn
  have c := h.pole.mul (hp.c.shifted_cell x y) hn
  have d := h.pole.mul (hp.d.shifted_cell x y) hn
  have ha := ((((h.lead.mul (hp.a.speed x y) hn).sub (c.sub b)).sub
    (h.turn.mul (hp.c.cell x y) hn)).sub (h.force.mul (hq.c.cell x y) hn)).checked
    hn (by decide) hx hy hc.1.1.1
  have hb := ((((h.lead.mul (hp.b.speed x y) hn).sub (d.add a)).sub
    (h.turn.mul (hp.d.cell x y) hn)).sub (h.force.mul (hq.d.cell x y) hn)).checked
    hn (by decide) hx hy hc.1.1.2
  have ht := (((((h.lead.mul (hp.c.speed x y) hn).add (a.add d)).add
    (h.turn.mul (hp.a.cell x y) hn)).add (h.drag.mul (hp.c.cell x y) hn)).add
    (h.force.mul (hq.a.cell x y) hn)).checked hn (by decide) hx hy hc.1.2
  have hu := (((((h.lead.mul (hp.d.speed x y) hn).add (b.sub c)).add
    (h.turn.mul (hp.b.cell x y) hn)).add (h.drag.mul (hp.d.cell x y) hn)).add
    (h.force.mul (hq.b.cell x y) hn)).checked hn (by decide) hx hy hc.2
  refine (N_components _).trans (le_trans ?_
    ((add_le_add (add_le_add ha hb) (add_le_add ht hu)).trans (by norm_num)))
  apply le_of_eq
  simp only [residual,K,J,D,Pack.Field.diff,Pack.Field.val,cut,Prod.fst_sub,Prod.snd_sub,
    Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Complex.sub_re,Complex.sub_im,
    Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,Complex.mul_re,
    Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.zero_re,Complex.zero_im,
    Complex.I_re,Complex.I_im]
  congr 3 <;> ring

end HawkingRadiation.WaveCert
