import HawkingRadiation.PackSum

/-! # Products of complex wave data in the wide radix -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open WaveCert

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000

structure PairCode where
  re : ℤ
  im : ℤ

def product (a b : State) : PairCode :=
  ⟨(spread a.a*spread b.a - spread a.b*spread b.b) +
    (spread a.c*spread b.c - spread a.d*spread b.d),
   (spread a.a*spread b.b + spread a.b*spread b.a) +
    (spread a.c*spread b.d + spread a.d*spread b.c)⟩

namespace PairCode

def plus (a b : PairCode) : PairCode := ⟨a.re+b.re,a.im+b.im⟩
def mix (a b : PairCode) := a.re*b.re + a.im*b.im
def square (a : PairCode) := a.mix a

structure Valid (a : PairCode) (x : ℝ) (z : ℂ) (b : ℕ := 2^300) : Prop where
  re : Wide 256 b a.re x ((unit:ℝ)^2*z.re)
  im : Wide 256 b a.im x ((unit:ℝ)^2*z.im)

variable {a b : State} {n : ℕ} {u v : Vec} {x : ℝ} {w z : ℂ} {c d : PairCode}

theorem product_ok (hn : n ≤ 128) (ha : a.Valid n x u) (hb : b.Valid n x v) :
    (product a b).Valid x (dot u v) (2^299) := by
  have ha := ha.weaken hn
  have hb := hb.weaken hn
  have hr {s : ℤ} {r : ℝ} (h : Entry s 128 x r) := h.wide (by decide)
  have he := (((hr ha.a).mul (hr hb.a)).sub ((hr ha.b).mul (hr hb.b))).add
    (((hr ha.c).mul (hr hb.c)).sub ((hr ha.d).mul (hr hb.d)))
  have hi := (((hr ha.a).mul (hr hb.b)).add ((hr ha.b).mul (hr hb.a))).add
    (((hr ha.c).mul (hr hb.d)).add ((hr ha.d).mul (hr hb.c)))
  constructor
  · simp only [dot,Complex.add_re,Complex.mul_re]
    convert he.weaken (by decide : _ ≤ 256) (by decide +kernel : _ ≤ 2^299) using 1
    · rfl
    ring
  simp only [dot,Complex.add_im,Complex.mul_im]
  convert hi.weaken (by decide : _ ≤ 256) (by decide +kernel : _ ≤ 2^299) using 1
  · rfl
  ring

theorem Valid.plus (ha : c.Valid x w (2^299)) (hb : d.Valid x z (2^299)) :
    (c.plus d).Valid x (w+z) := by
  constructor
  · rw [Complex.add_re,mul_add]
    exact (ha.re.add hb.re).weaken (by decide) (by decide +kernel)
  rw [Complex.add_im,mul_add]
  exact (ha.im.add hb.im).weaken (by decide) (by decide +kernel)

theorem Valid.up (ha : c.Valid x w (2^299)) : c.Valid x w :=
  ⟨ha.re.weaken le_rfl (by decide +kernel),ha.im.weaken le_rfl (by decide +kernel)⟩

open scoped ComplexConjugate

theorem Valid.mix (ha : c.Valid x w) (hb : d.Valid x z) :
    Wide 512 (2^612) (c.mix d) x ((unit:ℝ)^4*(conj w*z).re) := by
  have he := (ha.re.mul hb.re).add (ha.im.mul hb.im)
  rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  convert he.weaken (by decide : _ ≤ 512) (by decide +kernel : _ ≤ 2^612) using 1
  · rfl
  ring

theorem Valid.square (ha : c.Valid x w) :
    Wide 512 (2^612) c.square x ((unit:ℝ)^4*‖w‖^2) := by
  simpa only [Complex.conj_mul',← Complex.ofReal_pow,Complex.ofReal_re,PairCode.square] using ha.mix ha

end PairCode

end HawkingRadiation.Pack
