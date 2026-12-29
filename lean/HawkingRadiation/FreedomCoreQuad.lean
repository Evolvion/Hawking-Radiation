import HawkingRadiation.FreedomCoreData

/-!
# An inner layer by two quadratures

Write A for the lapse before multiplication by the core lapse,
Z = A(1−Q) and F = A²f. The choice S = Q/2 − fU/4, with U = rA′/A,
makes the regular equations triangular. In particular
(r²Z)′ = 2rA and (rF)′ = AZ. Both quadratures are affine in the
unnormalized temperature ε.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

def join (δ : ℝ) : ℝ := 1+δ^3
def edge (δ : ℝ) : ℝ := 1+δ^3/2

structure LayerData (δ γ ε : ℝ) : Prop where
  range : δ ∈ Ioc (0:ℝ) (1/100)
  lapse : γ ∈ Icc (δ+32*δ^3) 1
  temp : ε ∈ Icc (δ-8*δ^3) (δ+32*δ^3)

namespace Inner

variable {δ γ ε r : ℝ}

def quad (f : ℝ → ℝ) (r : ℝ) : ℝ := ∫ x in (1:ℝ)..r, f x

theorem dquad {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Ioi 0)) (hr : 0 < r) :
    HasDerivAt (quad f) (f r) r := by
  have hc := h.continuousOn
  exact intervalIntegral.integral_hasDerivAt_right
    (hc.mono (show uIcc (1:ℝ) r ⊆ Ioi 0 from fun _ hx =>
      lt_of_lt_of_le (lt_min zero_lt_one hr) hx.1)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hc.continuousAt (lt_mem_nhds hr))

theorem smooth_quad {f : ℝ → ℝ} (h : ContDiffOn ℝ ∞ f (Ioi 0)) :
    ContDiffOn ℝ ∞ (quad f) (Ioi 0) := by
  rw [contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi]
  exact ⟨fun _ hr => (dquad h hr).differentiableAt.differentiableWithinAt,
    h.congr (fun _ hr => (dquad h hr).deriv)⟩

def A (δ γ r : ℝ) := γ+(1-γ)*smoothTransition (2*(r-1)/δ^3)
def J (δ γ : ℝ) := quad (fun x => 2*x*A δ γ x)
def Z (δ γ ε r : ℝ) := (ε+J δ γ r)/r^2
def K (δ γ : ℝ) := quad (fun x => A δ γ x/x^2)
def H (δ γ : ℝ) := quad (fun x => A δ γ x * J δ γ x/x^2)
def F (δ γ ε r : ℝ) := (ε*K δ γ r + H δ γ r)/r

def Q (δ γ ε r : ℝ) := 1-Z δ γ ε r/A δ γ r
def U (δ γ r : ℝ) := r * deriv (A δ γ) r / A δ γ r
def f (δ γ ε r : ℝ) := F δ γ ε r / (A δ γ r)^2
def P (δ γ ε r : ℝ) := -Q δ γ ε r/2
def E (δ γ ε r : ℝ) := Q δ γ ε r/2 + f δ γ ε r*U δ γ r
def S (δ γ ε r : ℝ) := Q δ γ ε r/2 - f δ γ ε r*U δ γ r/4

theorem smooth_A (δ γ : ℝ) : ContDiff ℝ ∞ (A δ γ) := by unfold A; fun_prop

theorem dA (δ γ r : ℝ) : HasDerivAt (A δ γ) (deriv (A δ γ) r) r :=
  ((smooth_A δ γ).differentiable (by simp) r).hasDerivAt

theorem smooth_J' (δ γ : ℝ) :
    ContDiffOn ℝ ∞ (fun x => 2*x*A δ γ x) (Ioi 0) :=
  (contDiffOn_const.mul contDiffOn_id).mul (smooth_A δ γ).contDiffOn

theorem smooth_J (δ γ : ℝ) : ContDiffOn ℝ ∞ (J δ γ) (Ioi 0) :=
  smooth_quad (smooth_J' δ γ)

theorem smooth_K' (δ γ : ℝ) : ContDiffOn ℝ ∞ (fun x => A δ γ x/x^2) (Ioi 0) :=
  (smooth_A δ γ).contDiffOn.div (contDiffOn_id.pow 2)
    (fun _ hr => (pow_pos (mem_Ioi.mp hr) _).ne')

theorem smooth_H' (δ γ : ℝ) : ContDiffOn ℝ ∞ (fun x => A δ γ x * J δ γ x/x^2) (Ioi 0) :=
  ((smooth_A δ γ).contDiffOn.mul (smooth_J δ γ)).div (contDiffOn_id.pow 2)
    (fun _ hr => (pow_pos (mem_Ioi.mp hr) _).ne')

theorem smooth_Z (δ γ ε : ℝ) : ContDiffOn ℝ ∞ (Z δ γ ε) (Ioi 0) :=
  (contDiffOn_const.add (smooth_J δ γ)).div (contDiffOn_id.pow 2)
    (fun _ hr => (pow_pos (mem_Ioi.mp hr) _).ne')

theorem smooth_F (δ γ ε : ℝ) : ContDiffOn ℝ ∞ (F δ γ ε) (Ioi 0) :=
  ((contDiffOn_const.mul (smooth_quad (smooth_K' δ γ))).add
    (smooth_quad (smooth_H' δ γ))).div contDiffOn_id (fun _ hr => (mem_Ioi.mp hr).ne')

theorem dZ (δ γ ε : ℝ) (hr : 0 < r) :
    HasDerivAt (Z δ γ ε) (2*(A δ γ r-Z δ γ ε r)/r) r := by
  refine (((dquad (smooth_J' δ γ) hr).const_add ε).fun_div
    ((hasDerivAt_id' r).fun_pow 2) (by positivity)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,Z,J]
  field_simp

theorem dF (δ γ ε : ℝ) (hr : 0 < r) :
    HasDerivAt (F δ γ ε) ((A δ γ r*Z δ γ ε r-F δ γ ε r)/r) r := by
  refine ((((dquad (smooth_K' δ γ) hr).const_mul ε).fun_add
    (dquad (smooth_H' δ γ) hr)).fun_div (hasDerivAt_id' r) hr.ne').congr_deriv ?_
  unfold F Z K H
  field_simp

theorem A_left (δ γ : ℝ) : A δ γ 1 = γ := by simp [A]

theorem A_right (γ : ℝ) (hd : 0 < δ) (hr : edge δ ≤ r) : A δ γ r = 1 := by
  have h : 1 ≤ 2*(r-1)/δ^3 := (le_div_iff₀ (by positivity)).mpr (by unfold edge at hr; linarith)
  rw [A,smoothTransition.one_of_one_le h]; ring

theorem U_right (γ : ℝ) (hd : 0 < δ) (hr : edge δ < r) : U δ γ r = 0 := by
  have h : A δ γ =ᶠ[𝓝 r] fun _ => 1 := by
    filter_upwards [lt_mem_nhds hr] with x hx using A_right γ hd hx.le
  rw [U,h.deriv_eq,deriv_const',mul_zero,zero_div]

theorem Z_left (δ γ ε : ℝ) : Z δ γ ε 1 = ε := by simp [Z,J,quad]

theorem F_left (δ γ ε : ℝ) : F δ γ ε 1 = 0 := by simp [F,K,H,quad]

end Inner

end HawkingRadiation.Freedom
