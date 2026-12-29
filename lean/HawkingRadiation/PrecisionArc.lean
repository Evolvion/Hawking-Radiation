import HawkingRadiation.FixedEqualityReference
import HawkingRadiation.HarmonicIdentity

/-! # The exact charge-coordinate map for the harmonic integral -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision.Harmonic

open HawkingRadiation.ReferenceWave HawkingRadiation.Finite

open HawkingRadiation.Support

def x := X lStar
def T (c : ℝ) := K lStar c + lStar*G lStar c
def Z (c : ℝ) := G lStar c - T c
def z (c : ℝ) := muStar*lead limitSpeed (Stability.radius c)
def speed (c : ℝ) := Layer.lapse lStar c * Layer.f lStar c
def dz (c : ℝ) := -Layer.rate lStar c * exp (Z c)/(x c-1+c/x c)

def arc (c : ℝ) :=
  shell (lead limitSpeed (Stability.radius 0)) (lead limitSpeed (Stability.radius c))/(2*muStar^2)

def segment := Icc (0:ℝ) (1/4)

variable {c r : ℝ}

theorem left : (0:ℝ) ∈ segment := left_mem_Icc.mpr (by norm_num)
theorem right : (1/4:ℝ) ∈ segment := right_mem_Icc.mpr (by norm_num)

theorem x_mem (hc : c ∈ segment) : x c ∈ Ioo (2.3:ℝ) 3 := by
  have hh := X_mem lStar_mem hc
  change X lStar c ∈ _
  exact ⟨by linarith [hh.1],by linarith [hh.2]⟩

theorem xp (hc : c ∈ segment) : 0 < x c := by linarith [(x_mem hc).1]

theorem length (c : ℝ) : Layer.L lStar 0 c = muStar*exp (T c) := by
  have hh : Layer.L lStar 0 0 = muStar := Layer.outerMass_zero lStar
  rw [← hh]
  unfold Layer.L T
  rw [mul_assoc,← exp_add]
  simp only [K_zero,G_zero]
  ring_nf

theorem arc_radius (c : ℝ) : Stability.radius c = x c*(muStar*exp (T c)) := by
  rw [Stability.radius,show Stability.frameL = lStar from rfl,Layer.radius,length,x]

theorem xL : Stability.radius 0 = x 0*muStar := by
  simp [arc_radius,T]

theorem xR : Stability.radius (1/4) = x (1/4)*2 := by
  have hl : Layer.L lStar 0 (1/4) = 2 := by
    simpa only [show Layer.ci 0 = 1/4 by norm_num [Layer.ci],sub_zero] using Layer.L_core lStar 0
  rw [Stability.radius,show Stability.frameL = lStar from rfl,Layer.radius,hl,x]

theorem on_arc (hc : c ∈ segment) : limitSpeed (Stability.radius c) = speed c := by
  have hr := Fixed.radius_mem hc
  rw [Fixed.reference_speed (by linarith [hr.1]),Fixed.g,Fixed.A,Fixed.f,Fixed.M,Fixed.W,
    Fixed.L,Fixed.layer_charge hc,speed,Layer.f,Layer.Q]
  have hx : 0 < X lStar c := xp hc
  have hl := Layer.L_pos lStar c (by norm_num : (0:ℝ) < 2)
  rw [Stability.radius,show Stability.frameL = lStar from rfl,Layer.radius]
  field_simp
  ring

theorem radius_pos (hc : c ∈ segment) : 2 < Stability.radius c :=
  lt_trans (by norm_num) (Fixed.radius_mem hc).1

theorem travel_relation (hc : c ∈ segment) :
    muStar*travel limitSpeed (Stability.radius c)*Stability.radius c =
      exp (Z c)/(x c-1+c/x c) := by
  have hx := xp hc
  have hm := muStar_pos
  have hf : 0 < 1-1/x c+c/(x c)^2 :=
    lt_trans (by norm_num) (Layer.f_gt_half lStar_mem hc)
  have he : x c-1+c/x c = x c*(1-1/x c+c/(x c)^2) := by field_simp
  rw [travel,on_arc hc,arc_radius,he,Z,exp_sub]
  unfold speed Layer.lapse Layer.f Layer.Q
  rw [exp_neg]
  change muStar*(1/((exp (G lStar c))⁻¹*(1-1/x c+c/(x c)^2)*(x c*(muStar*exp (T c)))^2))*
    (x c*(muStar*exp (T c))) = _
  field_simp

theorem lead_at (hc : c ∈ segment) :
    HasDerivWithinAt (fun v => lead limitSpeed (Stability.radius v))
      (dz c/muStar) segment c := by
  have hm := muStar_pos
  refine ((lead_deriv (radius_pos hc)).comp_hasDerivWithinAt c
    (Layer.dradius lStar_mem 0 hc)).congr_deriv ?_
  change -travel limitSpeed (Stability.radius c)*(Stability.radius c*Layer.rate lStar c) = _
  rw [eq_div_iff hm.ne']
  unfold dz
  rw [mul_div_assoc,← travel_relation hc]
  ring

theorem dz_at (hc : c ∈ segment) : HasDerivWithinAt z (dz c) segment c := by
  exact ((lead_at hc).const_mul muStar).congr_deriv (mul_div_cancel₀ _ muStar_pos.ne')

theorem dshell {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    HasDerivAt (shell p) (kernel q) q := by
  have he : ContinuousOn kernel (Ioi 0) := fun _ hx => (kernel_cont hx).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right (kernel_integrable hp hq)
    (he.stronglyMeasurableAtFilter isOpen_Ioi q hq) (kernel_cont hq)

theorem arc_zero : arc 0 = 0 := by simp [arc,shell]

theorem darc (hc : c ∈ segment) :
    HasDerivWithinAt arc (z c*x c^4*exp (4*T c)*dz c) segment c := by
  have hp := lead_positive (radius_pos left).le
  have hq := lead_positive (radius_pos hc).le
  refine (((dshell hp hq).comp_hasDerivWithinAt c (lead_at hc)).div_const _).congr_deriv ?_
  have he : radius (lead limitSpeed (Stability.radius c)) = Stability.radius c := by
    rw [← coordinate_right (radius_pos hc).le,radius_coordinate (by linarith [radius_pos hc])]
  have hm := muStar_pos
  rw [kernel,he,z,arc_radius,show exp (4*T c) = exp (T c)^4 by
    simpa only [Nat.cast_ofNat] using exp_nat_mul (T c) 4]
  field_simp

end HawkingRadiation.Precision.Harmonic
