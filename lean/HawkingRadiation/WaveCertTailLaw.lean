import HawkingRadiation.WaveCertJet

/-! # Integer coefficients of the polynomial tail operator -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

def dyad (a : ℤ) := (a:ℝ) / unit

structure Band where
  center : ℤ
  width : ℤ

def Band.real (z : Band) (x : ℝ) : ℝ := dyad z.center + x * dyad z.width

def Band.code (z : Band) := rowCode z.center z.width

def Band.fit (z : Band) := rateFit [(z.center,z.width)]

theorem Band.factor {z : Band} (h : z.fit) (n : ℕ) (x y : ℝ) :
    Factor n x y z.code (z.real x) := by
  have hw := ofRate h n x y
  simpa only [real,dyad,code,rateEval,rateCode,mul_zero,add_zero,add_div,mul_div_assoc] using hw

/-- The three short coefficient lists act on the value, first
derivative and second derivative. Here c is either the unit or zero. -/
structure Law where
  c : ℤ
  a : ℤ
  b : ℤ

def Law.prime (s : Law) : List (ℤ × ℤ) := [(0,0),(-s.a,0),(2*s.b,0)]

def Law.drift (s : Law) : List (ℤ × ℤ) :=
  [(0,0),(2*s.c,0),(-3*s.a,0),(4*s.b,0)]

def Law.bend (s : Law) : List (ℤ × ℤ) :=
  [(0,0),(0,0),(s.c,0),(-s.a,0),(s.b,0)]

def Law.out (s : Law) := s.c-s.a+s.b

def Law.fit (s : Law) := rateFit s.prime && rateFit s.drift && rateFit s.bend &&
  s.out.natAbs ≤ limit

def Law.L (s : Law) (n : ℕ) (p : Jet) :=
  rateCode n s.drift * p.poly.diff + rateCode n s.bend * p.speed.diff +
    rateCode n s.prime * p.poly.full

def Law.edge (s : Law) (p : Jet) := s.out*p.poly.last + s.out*p.speed.last

def Law.f (s : Law) (y : ℝ) := dyad s.c - dyad s.a*y + dyad s.b*y^2

def Law.g (s : Law) (y : ℝ) := -dyad s.a + 2*dyad s.b*y

def Law.val (s : Law) (x y : ℝ) (p : Bi) :=
  (2*y*s.f y+y^2*s.g y)*(value x y (derivative p)/unit) +
  (y^2*s.f y)*(value x y (derivative (derivative p))/unit) +
  (y*s.g y)*(value x y p/unit)

def Law.tip (s : Law) (x : ℝ) (p : Bi) :=
  s.f 1*(value x 1 p/unit) + s.f 1*(value x 1 (derivative p)/unit)

variable {s : Law} {j : Jet} {n : ℕ} {p : Bi}

theorem Law.factors (hs : s.fit) (n : ℕ) (x y : ℝ) :
    Factor n x y (rateCode n s.drift) (2*y*s.f y+y^2*s.g y) ∧
    Factor n x y (rateCode n s.bend) (y^2*s.f y) ∧
    Factor n x y (rateCode n s.prime) (y*s.g y) ∧
    Factor n x y s.out (s.f 1) := by
  simp only [fit,Bool.and_eq_true,decide_eq_true_eq] at hs
  have hout : |s.out| ≤ (limit:ℤ) := by rw [← Int.natCast_natAbs]; omega
  refine ⟨?_,?_,?_,?_⟩
  · convert ofRate hs.1.1.2 n x y using 1
    simp [drift,f,g,dyad,rateEval]
    ring
  · convert ofRate hs.1.2 n x y using 1
    simp [bend,f,dyad,rateEval]
    ring
  · convert ofRate hs.1.1.1 n x y using 1
    simp [prime,g,dyad,rateEval]
    ring
  · convert scalar hout n x y using 1
    simp [out,f,dyad]
    ring

theorem Law.products (hs : s.fit) (hj : j.Rep n p) (hn : n ≤ 128) (x y : ℝ) :
    Products n (1+1+1) x y (s.L n j) (s.val x y p) := by
  obtain ⟨h₁,h₂,h₃,_⟩ := factors hs n x y
  exact ((h₁.mul (hj.tight.speed x y) hn).add (h₂.mul (hj.accel x y) hn)).add
    (h₃.mul (hj.tight.cell x y) hn)

theorem Law.endpoint (hs : s.fit) (hj : j.Rep n p) (hn : n ≤ 128) (x y : ℝ) :
    Products n (1+1) x y (s.edge j) (s.tip x p) := by
  have h := (factors hs n x y).2.2.2
  exact (h.mul (hj.tight.lastCell x y) hn).add (h.mul (hj.lastSpeed x y) hn)

end HawkingRadiation.WaveCert
