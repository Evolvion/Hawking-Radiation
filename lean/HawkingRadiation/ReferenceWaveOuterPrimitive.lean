import HawkingRadiation.ReferenceWaveOuterProject

/-! # Exact primitive for the regularized density

Only the common oscillatory term survives integration by parts.
The inverse-radius logarithm cancels against the derivative of B.
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer

open Osc

variable {z : ℝ}

def Zflat := Osc.Z (fun x => 1/x) 2
def phasePart (z : ℝ) := -4*U z/z^3 - 2*V z/z^2 - 4*C z/z
def freePart (z : ℝ) :=
  -sin z^2/(4*z^4) - 7/6*sin z*cos z/z^3 -
    (cos (2*z)/12-3/2)/z^2 - 11/6*sin (2*z)/z

theorem dU (hz : 0 < z) : HasDerivAt U (V z) z := by
  apply ((((hasDerivAt_sin z).fun_pow 2).fun_mul (dA hz)).fun_sub
    (((hasDerivAt_sin z).fun_mul (hasDerivAt_cos z)).fun_mul (dB hz))).congr_deriv
  rw [V,sin_two_mul,cos_two_mul']
  norm_num
  ring

theorem dV (hz : 0 < z) : HasDerivAt V (2*C z+sin z^2/z) z := by
  have hh := (hasDerivAt_id' z).const_mul 2
  apply ((hh.sin.fun_mul (dA hz)).fun_sub (hh.cos.fun_mul (dB hz))).congr_deriv
  rw [C,sin_two_mul,cos_two_mul']
  field_simp
  linear_combination sin z^2 * sin_sq_add_cos_sq z

theorem dC (hz : 0 < z) : HasDerivAt C (-2*V z+sin z*cos z/z) z := by
  have hh := (hasDerivAt_id' z).const_mul 2
  apply ((hh.cos.fun_mul (dA hz)).fun_add (hh.sin.fun_mul (dB hz))).congr_deriv
  rw [V,sin_two_mul,cos_two_mul']
  field_simp
  linear_combination sin z*cos z * sin_sq_add_cos_sq z

theorem dPhasePart (hz : 0 < z) : HasDerivAt phasePart
    (12*U z/z^4 - 2*sin z^2/z^3 + 8*V z/z - 4*sin z*cos z/z^2) z := by
  have ht := hasDerivAt_id' z
  apply (((((dU hz).const_mul (-4)).fun_div (ht.fun_pow 3) (by positivity)).fun_sub
    (((dV hz).const_mul 2).fun_div (ht.fun_pow 2) (by positivity))).fun_sub
      (((dC hz).const_mul 4).fun_div ht hz.ne')).congr_deriv
  norm_num
  field_simp
  ring

theorem dFreePart (hz : 0 < z) : HasDerivAt freePart
    (sin z^2/z^5 + 3*sin z*cos z/z^4 - 4/z^3 +
      2*sin z^2/z^3 + 4*sin z*cos z/z^2 - 11/3*cos (2*z)/z) z := by
  have ht := hasDerivAt_id' z
  have ds := hasDerivAt_sin z
  have h₂ := ht.const_mul 2
  have h₃ := (((ds.fun_pow 2).neg).fun_div ((ht.fun_pow 4).const_mul 4) (by positivity))
  have h₄ := (((ds.const_mul (7/6)).fun_mul (hasDerivAt_cos z)).fun_div
    (ht.fun_pow 3) (by positivity))
  have h₅ := (((h₂.cos.div_const 12).sub_const (3/2)).fun_div (ht.fun_pow 2) (by positivity))
  have h₆ := ((h₂.sin.const_mul (11/6)).fun_div ht hz.ne')
  apply (((h₃.fun_sub h₄).fun_sub h₅).fun_sub h₆).congr_deriv
  norm_num
  rw [sin_two_mul,cos_two_mul']
  field_simp
  ring_nf
  rw [sin_sq]
  ring

theorem Zflat_eq (hz : 0 < z) :
    Zflat z = 4*(1/z)*(cos (2*z)*B z+sin (2*z)*A z) :=
  invKernel.Z_eq hz.le 2

def smoothPart (z : ℝ) := phasePart z + freePart z - 16*A z^2 - 22/3*B z

theorem dSmoothPart (hz : 0 < z) :
    HasDerivAt smoothPart (F z-2*Zflat z-11/3/z) z := by
  apply ((((dPhasePart hz).fun_add (dFreePart hz)).fun_sub
    (((dA hz).fun_pow 2).const_mul 16)).fun_sub ((dB hz).const_mul (22/3))).congr_deriv
  rw [F,Zflat_eq hz,V,sin_two_mul,cos_two_mul']
  norm_num
  field_simp
  ring_nf
  rw [sin_sq]
  ring

theorem Zflat_cont : ContinuousOn Zflat (Ioi 0) := by
  intro z hz
  have hp : 0 < z := hz
  have ha := (dA hp).continuousAt
  have hb := (dB hp).continuousAt
  refine ContinuousWithinAt.congr (f := fun z => 4*(1/z)*(cos (2*z)*B z+sin (2*z)*A z))
    (ContinuousAt.continuousWithinAt (by fun_prop (disch := positivity)))
    (fun _ hx => Zflat_eq hx) (Zflat_eq hp)

theorem Zflat_bound (hz : 0 < z) : |Zflat z| ≤ 8 := by
  rw [Zflat_eq hz,abs_mul,abs_of_pos (by positivity : 0 < 4*(1/z))]
  have hh : |cos (2*z)*B z+sin (2*z)*A z| ≤ z+z := by
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans (B_bound hz.le))
      ((mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans (A_bound hz.le))
  exact (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(1/z))).trans_eq
    (by field_simp; ring)

theorem Zflat_integrable (hz : 0 < z) : IntervalIntegrable Zflat volume 0 z := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hz.le]
  apply Integrable.mono' (integrableOn_const (C := 8) (by rw [Real.volume_Ioc]; finiteness))
    ((Zflat_cont.mono Ioc_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioc)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_eq_abs]
  exact Zflat_bound hx.1

def primitive (z : ℝ) := smoothPart z + 2*(∫ v in (0:ℝ)..z, Zflat v)

theorem dPrimitive (hz : 0 < z) :
    HasDerivAt primitive (F z-11/3/z) z := by
  have hd := intervalIntegral.integral_hasDerivAt_right (Zflat_integrable hz)
    (Zflat_cont.stronglyMeasurableAtFilter isOpen_Ioi z hz)
    (Zflat_cont.continuousAt (isOpen_Ioi.mem_nhds hz))
  apply ((dSmoothPart hz).fun_add (hd.const_mul 2)).congr_deriv
  ring

theorem primitive_delta {m k x : ℝ} (hk : 0 < k) (hx : 0 < x) :
    HasDerivAt (fun x => m*k^2*primitive (k*x)) (density1 m k x-drift k m/x) x := by
  apply (((dPrimitive (mul_pos hk hx)).comp x ((hasDerivAt_id' x).const_mul k)).const_mul
    (m*k^2)).congr_deriv
  rw [density1_eq m hk hx,drift]
  field_simp

end HawkingRadiation.ReferenceWave.Outer
