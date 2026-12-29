import HawkingRadiation.Geometry
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FunProp

/-!
# Real spherical transfer

The independent variable is the thermal radius R. Write u = φ and
v = φ_y/k. The system below is the spherical wave equation in divergence
form, divided by k on its second row. The components need only be
differentiable on the interval used for a comparison.
-/

open Filter Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

/-- Finite-radius transfer is expressed using pairs of real solutions. -/
structure Wave (g : ℝ → ℝ) (k : ℝ) (s : Set ℝ) where
  u : ℝ → ℝ
  v : ℝ → ℝ
  du : ∀ {r}, r ∈ s → HasDerivAt u (k * v r / g r) r
  dflux : ∀ {r}, r ∈ s →
    HasDerivAt (fun x => x ^ 2 * v x) (-(k * r ^ 2 * u r) / g r) r

variable {g : ℝ → ℝ} {k a b t r : ℝ} {s : Set ℝ}

theorem mono_of_deriv {f : ℝ → ℝ} (hs : Convex ℝ s)
    (hd : ∀ r ∈ s, ∃ d, HasDerivAt f d r ∧ 0 ≤ d) : MonotoneOn f s := by
  apply monotoneOn_of_deriv_nonneg hs
    (fun r hr => (hd r hr).choose_spec.1.continuousAt.continuousWithinAt)
  · exact fun r hr => (hd r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro r hr
    obtain ⟨d, h, hpos⟩ := hd r (interior_subset hr)
    rwa [h.deriv]

theorem anti_of_deriv {f : ℝ → ℝ} (hs : Convex ℝ s)
    (hd : ∀ r ∈ s, ∃ d, HasDerivAt f d r ∧ d ≤ 0) : AntitoneOn f s := by
  apply antitoneOn_of_deriv_nonpos hs
    (fun r hr => (hd r hr).choose_spec.1.continuousAt.continuousWithinAt)
  · exact fun r hr => (hd r (interior_subset hr)).choose_spec.1.differentiableAt.differentiableWithinAt
  · intro r hr
    obtain ⟨d, h, hpos⟩ := hd r (interior_subset hr)
    rwa [h.deriv]

theorem constant_of_deriv {f : ℝ → ℝ} (hs : Convex ℝ s)
    (hd : ∀ r ∈ s, HasDerivAt f 0 r) (ha : a ∈ s) (hb : b ∈ s) : f a = f b := by
  have hm := mono_of_deriv hs (f := f) fun r hr => ⟨0, hd r hr, le_rfl⟩
  have hn := anti_of_deriv hs (f := f) fun r hr => ⟨0, hd r hr, le_rfl⟩
  rcases le_total a b with h | h
  · exact le_antisymm (hm ha hb h) (hn ha hb h)
  · exact le_antisymm (hn hb ha h) (hm hb ha h)

namespace Wave

variable (w z : Wave g k s)

theorem dv (hr : r ∈ s) (hr₀ : 0 < r) :
    HasDerivAt w.v (-(k * w.u r) / g r - 2 * w.v r / r) r := by
  have hd := (w.dflux hr).fun_div ((hasDerivAt_id' r).fun_pow 2) (pow_ne_zero 2 hr₀.ne')
  refine (hd.congr_of_eventuallyEq (f₁ := w.v) ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hr₀] with x hx
    exact (mul_div_cancel_left₀ _ (pow_ne_zero 2 hx.ne')).symm
  · simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
    rw [div_eq_mul_inv _ (g r), div_eq_mul_inv _ (g r)]
    field_simp

def energy (r : ℝ) : ℝ := w.u r ^ 2 + w.v r ^ 2

def wronskian (r : ℝ) : ℝ := r ^ 2 * (w.u r * z.v r - w.v r * z.u r)

theorem energy_nonneg (r : ℝ) : 0 ≤ w.energy r :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem denergy (hr : r ∈ s) (hr₀ : 0 < r) :
    HasDerivAt w.energy (-4 * w.v r ^ 2 / r) r := by
  refine (((w.du hr).fun_pow 2).fun_add ((w.dv hr hr₀).fun_pow 2)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

/-- Squared norm of the inverse-weighted state R²(u,v). -/
theorem dweighted (hr : r ∈ s) (hr₀ : 0 < r) :
    HasDerivAt (fun x => x ^ 4 * w.energy x) (4 * r ^ 3 * w.u r ^ 2) r := by
  refine (((hasDerivAt_id' r).fun_pow 4).fun_mul (w.denergy hr hr₀)).congr_deriv ?_
  unfold energy
  field_simp
  ring

theorem contraction (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) :
    AntitoneOn w.energy s := by
  apply anti_of_deriv hs
  intro r hr
  exact ⟨_, w.denergy hr (hpos hr),
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num)
      (sq_nonneg _)) (le_of_lt (hpos hr))⟩

theorem inward_contraction (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) :
    MonotoneOn (fun x => x ^ 4 * w.energy x) s := by
  apply mono_of_deriv hs
  intro r hr
  have hr₀ : 0 < r := hpos hr
  exact ⟨_, w.dweighted hr hr₀, by positivity⟩

theorem dwronskian (hr : r ∈ s) (hr₀ : 0 < r) :
    HasDerivAt (w.wronskian z) 0 r := by
  refine (((hasDerivAt_id' r).fun_pow 2).fun_mul
    (((w.du hr).fun_mul (z.dv hr hr₀)).fun_sub
      ((w.dv hr hr₀).fun_mul (z.du hr)))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, div_eq_mul_inv]
  field_simp
  ring

theorem wronskian_eq (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) (ha : a ∈ s) (hb : b ∈ s) :
    w.wronskian z a = w.wronskian z b :=
  constant_of_deriv hs (fun _ hr => w.dwronskian z hr (hpos hr)) ha hb

def combine (x y : ℝ) : Wave g k s where
  u r := x * w.u r + y * z.u r
  v r := x * w.v r + y * z.v r
  du := by
    intro r hr
    refine (((w.du hr).const_mul x).fun_add ((z.du hr).const_mul y)).congr_deriv ?_
    ring
  dflux := by
    intro r hr
    have d := ((w.dflux hr).const_mul x).fun_add ((z.dflux hr).const_mul y)
    refine (d.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with u
      ring
    · ring

theorem eq_of_data (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0)
    (ha : a ∈ s) (hb : b ∈ s) (hu : w.u a = z.u a) (hv : w.v a = z.v a) :
    w.u b = z.u b ∧ w.v b = z.v b := by
  let d := w.combine z 1 (-1)
  have he : d.energy a = 0 := by simp [d, energy, combine, hu, hv]
  have hb₀ : 0 < b := hpos hb
  have he' : d.energy b ≤ 0 := by
    rcases le_total a b with h | h
    · exact (d.contraction hs hpos ha hb h).trans_eq he
    · have h' := d.inward_contraction hs hpos hb ha h
      dsimp only at h'
      rw [he, mul_zero] at h'
      exact nonpos_of_mul_nonpos_right h' (pow_pos hb₀ 4)
  simp only [d, energy, combine, one_mul, neg_one_mul] at he'
  exact ⟨by nlinarith [sq_nonneg (w.v b + -z.v b)],
    by nlinarith [sq_nonneg (w.u b + -z.u b)]⟩

end Wave

/-- A complex-valued solution, implemented by its real and imaginary parts. -/
structure Solution (g : ℝ → ℝ) (k : ℝ) (s : Set ℝ) where
  re : Wave g k s
  im : Wave g k s

def wedge (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

def dot (z : ℂ) (x y : ℝ) : ℝ := z.re * x + z.im * y

/-- Euclidean operator norm at most one, in real coordinates. -/
def Contractive (z w : ℂ) : Prop :=
  ∀ x y : ℝ, dot z x y ^ 2 + dot w x y ^ 2 ≤ x ^ 2 + y ^ 2

namespace Solution

variable (P : Solution g k s)

def field (r : ℝ) : ℂ := ⟨P.re.u r, P.im.u r⟩
def velocity (r : ℝ) : ℂ := ⟨P.re.v r, P.im.v r⟩
def mix (x y : ℝ) : Wave g k s := P.re.combine P.im x y

theorem mix_energy (x y r : ℝ) : (P.mix x y).energy r =
    dot (P.field r) x y ^ 2 + dot (P.velocity r) x y ^ 2 := by
  simp only [mix, Wave.energy, Wave.combine, field, velocity, dot]
  ring

theorem det_eq (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) (ha : a ∈ s) (hb : b ∈ s) :
    b ^ 2 * wedge (P.field b) (P.velocity b) =
      a ^ 2 * wedge (P.field a) (P.velocity a) := by
  simpa only [field, velocity, wedge, Wave.wronskian, mul_comm] using
    P.re.wronskian_eq P.im hs hpos hb ha

/-- Real transfer with identity data at a. -/
structure FundamentalAt (a : ℝ) : Prop where
  left : P.field a = 1
  right : P.velocity a = Complex.I

theorem transfer (hs : Convex ℝ s) (hpos : s ⊆ Ioi 0) (ha : a ∈ s) (hb : b ∈ s)
    (hab : a ≤ b) (h : P.FundamentalAt a) :
    Contractive (P.field b) (P.velocity b) ∧
    wedge (P.field b) (P.velocity b) = (a / b) ^ 2 := by
  constructor
  · intro x y
    have hm := (P.mix x y).contraction hs hpos ha hb hab
    simpa [mix_energy, h.left, h.right, dot] using hm
  · have hd := P.det_eq hs hpos ha hb
    rw [h.left, h.right, show wedge 1 Complex.I = 1 by simp [wedge], mul_one] at hd
    rw [div_pow, eq_div_iff (pow_ne_zero 2 (show 0 < b from hpos hb).ne'), mul_comm]
    exact hd

end Solution

end HawkingRadiation.Transfer
