import HawkingRadiation.PackIon

/-! # Charged geometries and scaled coordinate changes -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set

structure Bin where
  a : ℤ
  b : ℤ
  deriving DecidableEq

namespace Bin

def center (f : Bin) : ℚ := ((f.a:ℚ)+f.b)/2^65
def delta (f : Bin) : ℚ := ((f.b:ℚ)-f.a)/2^65
def freq (f : Bin) (x : ℝ) : ℝ := f.center + x*f.delta

theorem freq_eq (f : Bin) (x : ℝ) :
    f.freq x = ((f.a:ℝ)+f.b+x*((f.b:ℝ)-f.a))/2^65 := by
  unfold freq center delta
  push_cast
  ring

end Bin

/-- Approximating lapse a + b/r + c/r², with a relative error
checked separately for each physical geometry. -/
structure Charge where
  a : ℚ
  b : ℚ
  c : ℚ
  deriving DecidableEq

namespace Charge

def core (a τ : ℚ) : Charge := ⟨a,τ-2*a,a-τ⟩
def tail (μ ν : ℚ) : Charge := ⟨1,-μ,ν⟩

def num (g : Charge) (r : ℚ) : ℚ := g.a*r^2 + g.b*r + g.c
def speed (g : Charge) (r : ℝ) : ℝ := (g.a*r^2 + g.b*r + g.c) / r^2

def ion (g : Charge) (f : Bin) (R S : ℚ) : Ion :=
  let h := S-R
  let p := g.num R
  let w := h*R^2/p
  ⟨h/R, h*(2*g.a*R+g.b)/p,g.a*h^2/p,w*f.center,w*f.delta⟩

def check (g : Charge) (f : Bin) (R S : ℚ) : Bool :=
  decide (1 < R) && decide (1 < S) && decide (0 < g.num R) && (g.ion f R S).check

def rate (g : Charge) (f : Bin) (n : ℕ) (R S : ℚ) := (g.ion f R S).rate n

def Accurate (g : Charge) (v : ℝ → ℝ) (r : ℝ) : Prop :=
  |g.speed r / v r - 1| ≤ 6/10^26

variable {g : Charge} {f : Bin} {R S : ℚ} {x y : ℝ}

theorem num_eq (g : Charge) (R : ℚ) :
    (g.num R:ℝ) = g.a*(R:ℝ)^2 + g.b*(R:ℝ) + g.c := by
  unfold num
  push_cast
  rfl

theorem ion_num (g : Charge) (f : Bin) (R S : ℚ) (y : ℝ) (hp : 0 < (g.num R:ℝ)) :
    (g.ion f R S).num y * (g.num R:ℝ) =
    (g.a:ℝ)*((R:ℝ)+((S:ℝ)-R)*y)^2 + g.b*((R:ℝ)+((S:ℝ)-R)*y) + g.c := by
  simp only [ion,Ion.num]
  push_cast
  field_simp
  rw [num_eq]
  ring

theorem ion_rad (g : Charge) (f : Bin) (R S : ℚ) (y : ℝ) (hr : 0 < (R:ℝ)) :
    (g.ion f R S).rad y = ((R:ℝ)+((S:ℝ)-R)*y)/R := by
  simp only [ion,Ion.rad]
  push_cast
  field_simp

theorem ion_cd (g : Charge) (f : Bin) (R S : ℚ) (x : ℝ) :
    ((g.ion f R S).c:ℝ)+x*(g.ion f R S).d =
      ((S:ℝ)-R)*(R:ℝ)^2/(g.num R:ℝ)*f.freq x := by
  simp only [ion,Bin.freq]
  push_cast
  ring

theorem ion_vel (g : Charge) (f : Bin) (R S : ℚ) (x y : ℝ)
    (hp : 0 < (g.num R:ℝ)) (hr : 0 < (R:ℝ))
    (ht : 0 < (R:ℝ)+((S:ℝ)-R)*y) (hn : 0 < (g.ion f R S).num y) :
    (g.ion f R S).vel x y =
      ((S:ℝ)-R)*f.freq x / g.speed ((R:ℝ)+((S:ℝ)-R)*y) := by
  rw [Ion.vel,speed,ion_cd,ion_rad _ _ _ _ _ hr,← ion_num _ f _ _ _ hp]
  field_simp

theorem ion_drag (g : Charge) (f : Bin) (R S : ℚ) (y : ℝ) (hr : 0 < (R:ℝ)) :
    (g.ion f R S).drag y = 2*|(S:ℝ)-R| / ((R:ℝ)+((S:ℝ)-R)*y) := by
  rw [Ion.drag,ion_rad _ _ _ _ _ hr]
  simp only [ion]
  push_cast
  rw [abs_div,abs_of_pos hr]
  field_simp

theorem charged_valid {v : ℝ → ℝ} (n : ℕ) (hx : |x| ≤ 1) (hc : g.check f R S)
    (hv : ∀ y ∈ Icc (0:ℝ) 1, g.Accurate v ((R:ℝ)+((S:ℝ)-R)*y)) :
    (g.rate f n R S).Valid n x (fun y => ((S:ℝ)-R)*f.freq x / v (R+((S:ℝ)-R)*y))
      (fun y => 2*|(S:ℝ)-R| / ((R:ℝ)+((S:ℝ)-R)*y)) 0 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hR,hS⟩,hp⟩,h⟩ := hc
  have hr : 0 < (R:ℝ) := by exact_mod_cast zero_lt_one.trans hR
  have hs : 0 < (S:ℝ) := by exact_mod_cast zero_lt_one.trans hS
  have hpos : 0 < (g.num R:ℝ) := by exact_mod_cast hp
  have he := Ion.valid h
  simp_rw [← ion_drag g f R S _ hr]
  refine he.rates n hx ?_
  intro y hy
  obtain ⟨_,hn,hv',_⟩ := he.bounds hx hy
  have ht : 0 < (R:ℝ)+((S:ℝ)-R)*y := by
    rcases le_total (R:ℝ) S with hu|hu
    · exact add_pos_of_pos_of_nonneg hr (mul_nonneg (sub_nonneg.mpr hu) hy.1)
    linarith only [hs,mul_le_mul_of_nonpos_left hy.2 (sub_nonpos.mpr hu)]
  have hn' : 0 < (g.ion f R S).num y := by linarith
  have hg : 0 < g.speed ((R:ℝ)+((S:ℝ)-R)*y) := by
    rw [speed,← ion_num g f R S y hpos]
    exact div_pos (mul_pos hn' hpos) (sq_pos_of_pos ht)
  let r := (R:ℝ)+((S:ℝ)-R)*y
  have H := hv y hy
  have eb : (g.ion f R S).vel x y - ((S:ℝ)-R)*f.freq x/v r =
      -((g.ion f R S).vel x y * (g.speed r/v r-1)) := by
    rw [ion_vel _ _ _ _ _ _ hpos hr ht hn']
    change _ / g.speed r - _ = -(_ / g.speed r * _)
    change 0 < g.speed r at hg
    rw [mul_sub,← mul_div_assoc,div_mul_cancel₀ _ hg.ne']
    ring
  change |_ - _ / v r| ≤ _
  rw [eb,abs_neg,abs_mul]
  exact (mul_le_mul hv' H (abs_nonneg _) (by norm_num)).trans (by norm_num)

end Charge

end HawkingRadiation.Pack
