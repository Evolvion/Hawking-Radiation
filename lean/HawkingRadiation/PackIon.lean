import HawkingRadiation.PackScalar

/-! # Rational rate witnesses on charged radial intervals -/
open Polynomial
noncomputable section
namespace HawkingRadiation.Pack

open Set Scalar

/-- All five numbers are in the local power basis.  The scaled lapse
numerator is 1 + l y + q y², and the scaled radius is 1 + e y. -/
structure Ion where
  e : ℚ
  l : ℚ
  q : ℚ
  c : ℚ
  d : ℚ

namespace Ion

def leading (p : Ion) : Series :=
  [(1,0),(p.e+p.l,0),(p.q+p.e*p.l,0),(p.e*p.q,0)]

def rotation (p : Ion) : Series :=
  [(p.c,p.d),(3*p.e*p.c,3*p.e*p.d),(3*p.e^2*p.c,3*p.e^2*p.d),
    (p.e^3*p.c,p.e^3*p.d)]

def brake (p : Ion) : Series :=
  [(2*|p.e|,0),(2*|p.e| *p.l,0),(2*|p.e| *p.q,0)]

def rate (p : Ion) (n : ℕ) : Rate :=
  ⟨rateCode n (coefficients p.leading),rateCode n (coefficients p.rotation),
   rateCode n (coefficients p.brake),0⟩

def check (p : Ion) : Bool :=
  decide (|p.e| ≤ 1/4) && decide (-(1/2) ≤ p.l) && decide (0 ≤ p.q) &&
  decide (|p.c|+|p.d| ≤ 4) &&
  rateFit (coefficients p.leading) && rateFit (coefficients p.rotation) &&
  rateFit (coefficients p.brake)

def rad (p : Ion) (y : ℝ) : ℝ := 1 + p.e*y
def num (p : Ion) (y : ℝ) : ℝ := 1 + p.l*y + p.q*y^2
def vel (p : Ion) (x y : ℝ) : ℝ := (p.c + x*p.d) * p.rad y ^ 2 / p.num y
def drag (p : Ion) (y : ℝ) : ℝ := 2*|(p.e:ℝ)| / p.rad y

variable {p : Ion} {x y : ℝ}

theorem eval_leading (p : Ion) (x y : ℝ) : val x y p.leading = p.rad y*p.num y := by
  simp only [leading,rad,num,val]
  push_cast
  ring

theorem eval_rotation (p : Ion) (x y : ℝ) : val x y p.rotation =
    (p.c+x*p.d) * p.rad y ^ 3 := by
  simp only [rotation,rad,val]
  push_cast
  ring

theorem eval_brake (p : Ion) (x y : ℝ) : val x y p.brake = 2*|(p.e:ℝ)| *p.num y := by
  simp only [brake,num,val]
  push_cast
  ring

structure Valid (p : Ion) : Prop where
  e : |(p.e:ℝ)| ≤ 1/4
  l : -(1/2:ℝ) ≤ p.l
  q : 0 ≤ (p.q:ℝ)
  cd : |(p.c:ℝ)| + |(p.d:ℝ)| ≤ 4
  ha : rateFit (coefficients p.leading)
  hb : rateFit (coefficients p.rotation)
  hc : rateFit (coefficients p.brake)

theorem valid (hp : p.check) : p.Valid := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨he,hl⟩,hq⟩,hd⟩,ha⟩,hb⟩,hc⟩ := hp
  exact ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr he,
    by simpa using (Rat.cast_le (K := ℝ)).mpr hl,by exact_mod_cast hq,by exact_mod_cast hd,
    ha,hb,hc⟩

theorem Valid.bounds (h : p.Valid) (hx : |x| ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    3/4 ≤ p.rad y ∧ 1/2 ≤ p.num y ∧ |p.vel x y| ≤ 14 ∧ |p.drag y| ≤ 14 := by
  have he := mul_le_mul h.e (show |y| ≤ 1 by rw [abs_of_nonneg hy.1]; exact hy.2)
    (abs_nonneg _) (by norm_num)
  rw [← abs_mul,abs_le] at he
  have hr : 3/4 ≤ p.rad y := by unfold rad; linarith
  have hu : p.rad y ≤ 5/4 := by unfold rad; linarith
  have hn : 1/2 ≤ p.num y := by
    unfold num
    linarith only [mul_le_mul_of_nonneg_right h.l hy.1,hy.2,
      mul_nonneg h.q (sq_nonneg y)]
  refine ⟨hr,hn,?_,?_⟩
  · have ht : |(p.c:ℝ)+x*p.d| ≤ 4 := by
      apply (abs_add_le ..).trans
      rw [abs_mul]
      exact (add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hx)).trans h.cd
    unfold vel
    rw [abs_div,abs_of_pos (by linarith : 0 < p.num y),div_le_iff₀ (by linarith),abs_mul,
      abs_of_nonneg (sq_nonneg (p.rad y))]
    exact (mul_le_mul ht (pow_le_pow_left₀ (by linarith) hu 2)
      (sq_nonneg _) (by norm_num)).trans (by linarith)
  unfold drag
  rw [abs_div,abs_of_pos (by linarith : 0 < p.rad y),div_le_iff₀ (by linarith),
    abs_of_nonneg (by positivity)]
  linarith only [h.e,hr]

theorem Valid.rates {ρ : ℝ → ℝ} (h : p.Valid) (n : ℕ) (hx : |x| ≤ 1)
    (ht : ∀ y ∈ Icc (0:ℝ) 1, |p.vel x y - ρ y| ≤ 9/10^25) :
    (p.rate n).Valid n x ρ p.drag 0 := by
  obtain ⟨A,ha,ea,hA⟩ := rep h.ha n hx
  obtain ⟨B,hb,eb,hB⟩ := rep h.hb n hx
  obtain ⟨C,hc,ec,hC⟩ := rep h.hc n hx
  refine ⟨A,B,C,0,⟨ha,hb,hc,Grid.zero _ _ _,ea,eb,ec,map_zero _⟩,?_⟩
  have hh (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      1/4 ≤ val x y p.leading ∧ 0 < p.rad y ∧ 0 < p.num y ∧
      |p.vel x y| ≤ 14 ∧ |p.drag y| ≤ 14 := by
    obtain ⟨hr,hn,hv,hd⟩ := h.bounds hx hy
    refine ⟨?_,by linarith,by linarith,hv,hd⟩
    rw [eval_leading]
    nlinarith only [hr,hn]
  have hb' (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      (unit:ℝ)/16 ≤ value x y A ∧
      |value x y B / value x y A - p.vel x y| ≤ 1/10^27 := by
    obtain ⟨hl,_,hp,hv,_⟩ := hh y hy
    refine ratio (hA y hy) (hB y hy) hl ?_ hv
    rw [eval_leading,eval_rotation,vel]
    field_simp
  refine ⟨fun y hy => (hb' y hy).1,?_,?_,?_⟩
  · intro y hy
    exact (abs_sub_le _ (p.vel x y) _).trans ((add_le_add (hb' y hy).2 (ht y hy)).trans
      (by norm_num [rateError]))
  · intro y hy
    obtain ⟨hl,hr,_,_,hd⟩ := hh y hy
    refine (ratio (hA y hy) (hC y hy) hl ?_ hd).2.trans (by norm_num [rateError])
    rw [eval_leading,eval_brake,drag]
    field_simp
  intro y _
  simp [rateError]

end Ion

end HawkingRadiation.Pack
