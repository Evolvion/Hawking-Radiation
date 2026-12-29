import HawkingRadiation.WaveCertTailLaw

/-! # Tail residual and row certification at the dyadic parameter values -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

structure TailData where
  z : Band
  α : ℤ
  γ : ℤ
  a : ℤ
  b : ℤ

def TailData.basic (d : TailData) : Law := ⟨unit,d.α,d.γ⟩
def TailData.change (d : TailData) : Law := ⟨0,d.a,d.b⟩

def TailData.fit (d : TailData) := d.z.fit && d.basic.fit && d.change.fit

def TailData.res (d : TailData) (n : ℕ) (p q : Trace) : Bool :=
  let u := (-d.z.code)*p.im.poly.diff
  let v := d.z.code*p.re.poly.diff
  smallResidual n 80 (u+u - d.basic.L n p.re - d.change.L n q.re) &&
  smallResidual n 80 (v+v - d.basic.L n p.im - d.change.L n q.im)

def TailData.edge (d : TailData) (p q : Trace) : State :=
  let u := d.z.code*p.re.poly.last
  let v := d.z.code*p.im.poly.last
  ⟨d.basic.edge p.re + d.change.edge q.re + v,
   d.basic.edge p.im + d.change.edge q.im - u, u, v⟩

def endCheck (n : ℕ) (a b : State) : Bool :=
  b.stored n && smallResidual n 1 (a.a-unit*b.a) && smallResidual n 1 (a.b-unit*b.b) &&
  smallResidual n 1 (a.c-unit*b.c) && smallResidual n 1 (a.d-unit*b.d)

variable {d : TailData} {n : ℕ} {x y : ℝ} {p q : Trace} {P Q : Pair}

theorem TailData.basic_f (d : TailData) (y : ℝ) :
    d.basic.f y = farF (dyad d.α) (dyad d.γ) y := by
  simp only [basic,Law.f,farF,dyad,Int.cast_natCast,div_self (ne_of_gt unit_pos)]

theorem TailData.change_f (d : TailData) (y : ℝ) :
    d.change.f y = farChange (dyad d.a) (dyad d.b) y := by
  simp [change,Law.f,farChange,dyad]

theorem TailData.residual (hn : n ≤ 128) (hd : d.fit)
    (hp : p.Rep n P) (hq : q.Rep n Q) (hr : d.res n p q)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖farRes (d.z.real x) (dyad d.α) (dyad d.γ) y (P.val x) -
      farL (farChange (dyad d.a) (dyad d.b) y) (farG (dyad d.a) (dyad d.b) y) y
        (Q.val x)‖ ≤ 4/10^16 := by
  simp only [fit,res,Bool.and_eq_true] at hd hr
  have hz := Band.factor hd.1.1 n x y
  have u := hz.neg.mul (hp.im.tight.speed x y) hn
  have v := hz.mul (hp.re.tight.speed x y) hn
  have hu := (((u.add u).sub (Law.products hd.1.2 hp.re hn x y)).sub
    (Law.products hd.2 hq.re hn x y)).checked hn (by decide) hx hy hr.1
  have hv := (((v.add v).sub (Law.products hd.1.2 hp.im hn x y)).sub
    (Law.products hd.2 hq.im hn x y)).checked hn (by decide) hx hy hr.2
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  refine le_trans ?_ ((add_le_add hu hv).trans (by norm_num))
  apply le_of_eq
  simp only [Law.val,basic_f,change_f]
  simp only [farRes,farL,Pair.deriv_val,Pair.diff,Pair.val,Law.g,
    basic,change,farG,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.re_ofNat,Complex.im_ofNat]
  congr 2 <;> ring


theorem finish_product {j : ℕ} {a b : ℤ} {u v : ℝ} (hn : n ≤ 128) (hj : j+1 ≤ 16)
    (hx : |x| ≤ 1) (h : Products n j x 0 a u) (hv : Entry b n x v)
    (hs : smallResidual n 1 (a-unit*b)) : |u-v| ≤ 2/10^18 := by
  have he := (h.sub ((unity n x 0).mul (ofEntry hv 0) hn)).checked hn hj hx
    (by norm_num) hs
  simpa only [one_mul,Nat.cast_one] using he

theorem TailData.row {s : State} {w : Vec} (hn : n ≤ 128) (hd : d.fit)
    (hp : p.Rep n P) (hq : q.Rep n Q) (hr : endCheck n (d.edge p q) s)
    (hx : |x| ≤ 1) (hs : s.Valid n x w) :
    N (farRowChange (d.z.real x) (dyad d.α) (dyad d.γ) (dyad d.a) (dyad d.b)
      (Q.val x) (P.val x) - w) ≤ 1/10^17 := by
  simp only [fit,endCheck,edge,Bool.and_eq_true] at hd hr
  have hz := Band.factor hd.1.1 n x 0
  have u := hz.mul (hp.re.tight.lastCell x 0) hn
  have v := hz.mul (hp.im.tight.lastCell x 0) hn
  have a := (Law.endpoint hd.1.2 hp.re hn x 0).add (Law.endpoint hd.2 hq.re hn x 0)
  have b := (Law.endpoint hd.1.2 hp.im hn x 0).add (Law.endpoint hd.2 hq.im hn x 0)
  have ha := finish_product hn (by decide) hx (a.add v) hs.a hr.1.1.1.2
  have hb := finish_product hn (by decide) hx (b.sub u) hs.b hr.1.1.2
  have hc := finish_product hn (by decide) hx u hs.c hr.1.2
  have hD := finish_product hn (by decide) hx v hs.d hr.2
  apply (N_components _).trans
  refine le_trans ?_ ((add_le_add (add_le_add ha hb) (add_le_add hc hD)).trans (by norm_num))
  apply le_of_eq
  simp only [Law.tip,basic_f,change_f,farRowChange,Pair.deriv_val,Pair.diff,Pair.val,
    Prod.fst_sub,Prod.snd_sub,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  congr 3 <;> ring

end HawkingRadiation.WaveCert
