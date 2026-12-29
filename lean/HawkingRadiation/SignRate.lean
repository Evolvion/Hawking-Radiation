import HawkingRadiation.PackCharged
import HawkingRadiation.SignStep

/-! # The polynomial step operator at the Schwarzschild endpoint

For r = R + h y the leading coefficient is
(r / R) ((r - 1) / (R - 1))². This clears both inverse-speed poles
without a small denominator at the matching radius. -/

open Set
noncomputable section
namespace HawkingRadiation.Pack

open Scalar

/-- Slopes of the normalized radius and horizon distance, and the
constant and linear frequency terms in the two sources. -/
structure Spike where
  e : ℚ
  d : ℚ
  c₀ : ℚ
  c₁ : ℚ
  a₀ : ℚ
  a₁ : ℚ
  b₀ : ℚ
  b₁ : ℚ

namespace Spike

def leading (p : Spike) : Series :=
  [(1,0),(p.e+2*p.d,0),(2*p.e*p.d+p.d^2,0),(p.e*p.d^2,0)]

def rotation (p : Spike) : Series :=
  [(p.c₀,p.c₁),((2*p.e+p.d)*p.c₀,(2*p.e+p.d)*p.c₁),
    ((p.e^2+2*p.e*p.d)*p.c₀,(p.e^2+2*p.e*p.d)*p.c₁),
    (p.e^2*p.d*p.c₀,p.e^2*p.d*p.c₁)]

def brake (p : Spike) : Series :=
  [(-2*p.e,0),(-4*p.e*p.d,0),(-2*p.e*p.d^2,0)]

def force (p : Spike) : Series :=
  [(p.a₀,p.a₁),(p.b₀+p.e*p.a₀,p.b₁+p.e*p.a₁),(p.e*p.b₀,p.e*p.b₁)]

def rate (p : Spike) (n : ℕ) : Rate :=
  ⟨rateCode n (coefficients p.leading),rateCode n (coefficients p.rotation),
   rateCode n (coefficients p.brake),rateCode n (coefficients p.force)⟩

def good (p : Spike) : Bool :=
  decide (|p.e| ≤ 1/3) && decide (|p.d| ≤ 1/3) &&
  decide (|p.c₀|+|p.c₁| ≤ 6) &&
  decide (|p.a₀|+|p.a₁|+|p.b₀|+|p.b₁| ≤ 4) &&
  rateFit (coefficients p.leading) && rateFit (coefficients p.rotation) &&
  rateFit (coefficients p.brake) && rateFit (coefficients p.force)

def rad (p : Spike) (y : ℝ) : ℝ := 1+p.e*y
def gap (p : Spike) (y : ℝ) : ℝ := 1+p.d*y
def vel (p : Spike) (x y : ℝ) : ℝ := (p.c₀+x*p.c₁)*p.rad y/p.gap y
def drag (p : Spike) (y : ℝ) : ℝ := -2*p.e/p.rad y
def turn (p : Spike) (x y : ℝ) : ℝ := (p.a₀+x*p.a₁+y*(p.b₀+x*p.b₁))/p.gap y^2

variable {p : Spike} {x y : ℝ}

theorem eval_leading (p : Spike) (x y : ℝ) : val x y p.leading = p.rad y*p.gap y^2 := by
  simp only [leading,rad,gap,val]
  push_cast
  ring

theorem eval_rotation (p : Spike) (x y : ℝ) :
    val x y p.rotation = (p.c₀+x*p.c₁)*p.rad y^2*p.gap y := by
  simp only [rotation,rad,gap,val]
  push_cast
  ring

theorem eval_brake (p : Spike) (x y : ℝ) :
    val x y p.brake = -2*p.e*p.gap y^2 := by
  simp only [brake,gap,val]
  push_cast
  ring

theorem eval_force (p : Spike) (x y : ℝ) :
    val x y p.force = (p.a₀+x*p.a₁+y*(p.b₀+x*p.b₁))*p.rad y := by
  simp only [force,rad,val]
  push_cast
  ring

structure Valid (p : Spike) : Prop where
  e : |(p.e:ℝ)| ≤ 1/3
  d : |(p.d:ℝ)| ≤ 1/3
  c : |(p.c₀:ℝ)|+|(p.c₁:ℝ)| ≤ 6
  f : |(p.a₀:ℝ)|+|(p.a₁:ℝ)|+|(p.b₀:ℝ)|+|(p.b₁:ℝ)| ≤ 4
  ha : rateFit (coefficients p.leading)
  hb : rateFit (coefficients p.rotation)
  hc : rateFit (coefficients p.brake)
  hf : rateFit (coefficients p.force)

theorem valid (hp : p.good) : p.Valid := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨he,hd⟩,hc⟩,hf⟩,ha⟩,hb⟩,h₁⟩,h₂⟩ := hp
  exact ⟨by simpa using (Rat.cast_le (K := ℝ)).mpr he,
    by simpa using (Rat.cast_le (K := ℝ)).mpr hd,
    by exact_mod_cast hc,by exact_mod_cast hf,ha,hb,h₁,h₂⟩

private theorem affine_bound (hx : |x| ≤ 1) (a b : ℝ) :
    |a+x*b| ≤ |a|+|b| := by
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) hx) _

private theorem slope_bound {s : ℝ} (hs : |s| ≤ 1/3) (hy : y ∈ Icc (0:ℝ) 1) :
    2/3 ≤ 1+s*y ∧ 1+s*y ≤ 4/3 := by
  have hh : |s*y| ≤ 1/3 := by
    rw [abs_mul,abs_of_nonneg hy.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hy.2).trans hs
  rw [abs_le] at hh
  constructor <;> linarith

theorem Valid.bounds (h : p.Valid) (hx : |x| ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    1/4 ≤ val x y p.leading ∧ 0 < p.rad y ∧ 0 < p.gap y ∧
    |p.vel x y| ≤ 14 ∧ |p.drag y| ≤ 14 ∧ |p.turn x y| ≤ 10 := by
  have hr : 2/3 ≤ p.rad y ∧ p.rad y ≤ 4/3 := slope_bound h.e hy
  have hg : 2/3 ≤ p.gap y := (slope_bound h.d hy).1
  have h₁ : 0 < p.rad y := by linarith
  have h₂ : 0 < p.gap y := by linarith
  have hsq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2/3) hg 2
  refine ⟨?_,h₁,h₂,?_,?_,?_⟩
  · rw [eval_leading]
    exact (show (1:ℝ)/4 ≤ 2/3*(2/3)^2 by norm_num).trans
      (mul_le_mul hr.1 hsq (by norm_num) h₁.le)
  · rw [vel,abs_div,abs_of_pos h₂,div_le_iff₀ h₂,abs_mul,abs_of_pos h₁]
    exact (mul_le_mul ((affine_bound hx _ _).trans h.c) hr.2 h₁.le (by norm_num)).trans
      (by linarith only [hg])
  · rw [drag,abs_div,abs_of_pos h₁,div_le_iff₀ h₁,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [h.e,hr.1]
  rw [turn,abs_div,abs_of_pos (sq_pos_of_pos h₂),div_le_iff₀ (sq_pos_of_pos h₂)]
  refine (affine_bound (by rw [abs_of_nonneg hy.1]; exact hy.2) _ _).trans
    ((add_le_add (affine_bound hx _ _) (affine_bound hx _ _)).trans ?_)
  linarith only [h.f,hsq]


theorem Valid.rates (h : p.Valid) (n : ℕ) (hx : |x| ≤ 1) :
    (p.rate n).Valid n x (p.vel x) p.drag (p.turn x) := by
  obtain ⟨A,ha,ea,hA⟩ := rep h.ha n hx
  obtain ⟨B,hb,eb,hB⟩ := rep h.hb n hx
  obtain ⟨C,hc,ec,hC⟩ := rep h.hc n hx
  obtain ⟨F,hf,ef,hF⟩ := rep h.hf n hx
  refine ⟨A,B,C,F,⟨ha,hb,hc,hf,ea,eb,ec,ef⟩,?_⟩
  have hh (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      (unit:ℝ)/16 ≤ value x y A ∧
      |value x y B / value x y A - p.vel x y| ≤ 1/10^27 := by
    obtain ⟨hl,_,hp,hv,_,_⟩ := h.bounds hx hy
    refine ratio (hA y hy) (hB y hy) hl ?_ hv
    rw [eval_leading,eval_rotation,vel]
    field_simp
  refine ⟨fun y hy => (hh y hy).1,fun y hy => (hh y hy).2.trans (by norm_num [rateError]),?_,?_⟩
  · intro y hy
    obtain ⟨hl,hr,_,_,hd,_⟩ := h.bounds hx hy
    refine (ratio (hA y hy) (hC y hy) hl ?_ hd).2.trans (by norm_num [rateError])
    rw [eval_leading,eval_brake,drag]
    field_simp
  intro y hy
  obtain ⟨hl,_,hg,_,_,hs⟩ := h.bounds hx hy
  refine (ratio (hA y hy) (hF y hy) hl ?_ (hs.trans (by norm_num : (10:ℝ) ≤ 14))).2.trans
    (by norm_num [rateError])
  rw [eval_leading,eval_force,turn]
  field_simp

end Spike

namespace Schwarzschild

open Response.Endpoint

/-- Rational inputs are the two radii in decreasing order and an exact
dyadic interval in physical frequency. -/
def spike (f : Bin) (R S : ℚ) : Spike :=
  let h := S-R
  let d := (1:ℚ)/10000
  let c := h*R/(R-1)
  let a := h*d/(R-1)^2 * (1+4*d-2*(R-1))
  let b := h*d/(R-1)^2 * (-2*h)
  ⟨h/R,h/(R-1),c*f.center,c*f.delta,a*f.center,a*f.delta,b*f.center,b*f.delta⟩

def check (f : Bin) (R S : ℚ) : Bool :=
  decide (10001/10000 ≤ S) && decide (S < R) && (spike f R S).good

def rate (f : Bin) (n : ℕ) (R S : ℚ) : Rate := (spike f R S).rate n

variable {f : Bin} {R S : ℚ} {k x y : ℝ}

private theorem rad_eq (f : Bin) (R S : ℚ) (y : ℝ) (hr : 0 < (R:ℝ)) :
    (spike f R S).rad y = ((R:ℝ)+((S:ℝ)-R)*y)/R := by
  simp only [Spike.rad,spike]
  push_cast
  field_simp

private theorem gap_eq (f : Bin) (R S : ℚ) (y : ℝ) (hr : 1 < (R:ℝ)) :
    (spike f R S).gap y = ((R:ℝ)+((S:ℝ)-R)*y-1)/(R-1) := by
  have hn := sub_pos.mpr hr
  simp only [Spike.gap,spike]
  push_cast
  field_simp
  ring

private theorem c_eq (f : Bin) (R S : ℚ) (x : ℝ) :
    ((spike f R S).c₀:ℝ)+x*(spike f R S).c₁ =
      ((S:ℝ)-R)*R/(R-1)*f.freq x := by
  simp only [spike,Bin.freq]
  push_cast
  ring

private theorem ab_eq (f : Bin) (R S : ℚ) (x y : ℝ) :
    ((spike f R S).a₀:ℝ)+x*(spike f R S).a₁+y*((spike f R S).b₀+x*(spike f R S).b₁) =
      ((S:ℝ)-R)*(radius-1)/(R-1)^2*(1+4*(radius-1)-2*((R:ℝ)+((S:ℝ)-R)*y-1))*f.freq x := by
  simp only [spike,radius,Bin.freq]
  push_cast
  ring

private theorem vel_eq (hf : f.freq x = scale*k) (hr : 1 < (R:ℝ))
    (ht : 1 < (R:ℝ)+((S:ℝ)-R)*y) :
    (spike f R S).vel x y = ((S:ℝ)-R)*Response.Endpoint.rate k (R+((S:ℝ)-R)*y) := by
  have hp := zero_lt_one.trans hr
  have hq := zero_lt_one.trans ht
  have hh := sub_pos.mpr hr
  have hl := sub_pos.mpr ht
  rw [Spike.vel,c_eq,rad_eq _ _ _ _ hp,gap_eq _ _ _ _ hr,hf,Response.Endpoint.rate,
    show 1 - 1/((R:ℝ)+((S:ℝ)-R)*y) =
      ((R:ℝ)+((S:ℝ)-R)*y-1)/((R:ℝ)+((S:ℝ)-R)*y) by field_simp]
  field_simp

private theorem drag_eq (f : Bin) (R S : ℚ) (y : ℝ) (hr : 0 < (R:ℝ)) :
    (spike f R S).drag y = -2*((S:ℝ)-R)/((R:ℝ)+((S:ℝ)-R)*y) := by
  rw [Spike.drag,rad_eq _ _ _ _ hr]
  simp only [spike]
  push_cast
  field_simp

private theorem turn_eq (hf : f.freq x = scale*k) (hr : 1 < (R:ℝ))
    (ht : radius ≤ (R:ℝ)+((S:ℝ)-R)*y) :
    (spike f R S).turn x y = ((S:ℝ)-R)*coupling k (R+((S:ℝ)-R)*y) := by
  have hq := radius_gt.trans_le ht
  have hh := sub_pos.mpr hr
  have hl := sub_pos.mpr hq
  rw [Spike.turn,ab_eq,gap_eq _ _ _ _ hr,hf,coupling,tangent,Response.schwarzschild_tangent hq radius_gt,
    ite_eq_right ht.not_gt]
  field_simp

/-- All four rounded polynomials satisfy the physical spike panel
conditions. The bound on the coupling includes both endpoints. -/
theorem sound (n : ℕ) (hx : |x| ≤ 1) (hf : f.freq x = scale*k)
    (hc : check f R S) :
    (S:ℝ)-R < 0 ∧ radius ≤ (R:ℝ)+((S:ℝ)-R) ∧
    (rate f n R S).Valid n x
      (fun y => ((S:ℝ)-R)*Response.Endpoint.rate k (R+((S:ℝ)-R)*y))
      (fun y => -2*((S:ℝ)-R)/((R:ℝ)+((S:ℝ)-R)*y))
      (fun y => ((S:ℝ)-R)*coupling k (R+((S:ℝ)-R)*y)) ∧
    ∀ y ∈ Ioo (0:ℝ) 1, |((S:ℝ)-R)*coupling k (R+((S:ℝ)-R)*y)| ≤ 10 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨hs,hr⟩,hp⟩ := hc
  have hs' : radius ≤ (S:ℝ) := by simpa [radius] using (Rat.cast_le (K := ℝ)).mpr hs
  have hr' : (S:ℝ) < R := by exact_mod_cast hr
  have hh := sub_neg.mpr hr'
  have hl := (radius_gt.trans_le hs').trans hr'
  have h := Spike.valid hp
  have hm (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : radius ≤ (R:ℝ)+((S:ℝ)-R)*y := by
    linarith only [hs',mul_le_mul_of_nonpos_left hy.2 hh.le]
  refine ⟨hh,by linarith only [hs'],?_,?_⟩
  · obtain ⟨A,B,C,F,hd,ha⟩ := h.rates n hx
    refine ⟨A,B,C,F,hd,ha.leading,?_,?_,?_⟩
    · intro y hy
      rw [← vel_eq hf hl (radius_gt.trans_le (hm y hy))]
      exact ha.turn y hy
    · intro y hy
      rw [← drag_eq f R S y (zero_lt_one.trans hl)]
      exact ha.damp y hy
    intro y hy
    rw [← turn_eq hf hl (hm y hy)]
    exact ha.force y hy
  intro y hy
  rw [← turn_eq hf hl (hm y (Ioo_subset_Icc_self hy))]
  exact (h.bounds hx (Ioo_subset_Icc_self hy)).2.2.2.2.2

end Schwarzschild

end HawkingRadiation.Pack
