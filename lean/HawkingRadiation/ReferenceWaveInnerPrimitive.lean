import HawkingRadiation.ReferenceWaveQuadratic
import HawkingRadiation.ReferenceWaveInnerFinite

/-! # A primitive for the inner second variation

The driven phase decomposes into the two real components of an
oscillatory integral. Differentiating the resulting boundary terms
leaves one Fourier mode and the universal quadratic kernel.
-/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.ReferenceWave.Inner
open Throat

def L := Osc.scaled (4*π)
def U (k : ℝ) := Osc.A L (2*k)
def V (k : ℝ) := Osc.B L (2*k)
def driven (k s : ℝ) := sin (k*s)*U k s-cos (k*s)*V k s
def quad (k : ℝ) := Osc.Z L (2*k)
def scaleRatio (k : ℝ) := k/(2*π)

theorem kernel : Osc.Kernel L := Osc.scaledKernel (by positivity)
theorem loss_formula {k : ℝ} (hk : 0 < k) : loss k = 4*k*Finite.sineFactor (scaleRatio k) := by
  rw [loss_eq hk,Spectrum.b_eq_coth hk,Finite.sineFactor,scaleRatio,
    show π*(k/(2*π)) = k/2 by field_simp]
  field_simp

variable {s k : ℝ}

theorem integral_quad (hk : 0 < k) : IntegrableOn (quad k) (Ioi 0) ∧
    (∫ s in Ioi 0, quad k s) = 2*Finite.riccatiLimit (scaleRatio k) := by
  rw [show scaleRatio k = 2*k/(4*π) by unfold scaleRatio; ring]
  exact Osc.Z_scaled (by positivity) (by positivity)

theorem factor_eq (s : ℝ) : s*L s = factor s := by
  unfold L Osc.scaled Osc.unit factor
  ring

theorem radial_eq (A s : ℝ) : radial1 A s = L s/A := by
  unfold radial1 L Osc.scaled Osc.unit
  ring

theorem dL (hs : 0 < s) : HasDerivAt L (-W s) s := by
  have hp := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  apply (((hasDerivAt_const s (1:ℝ)).fun_div
    ((((hasDerivAt_id' s).const_mul (4*π)).exp).sub_const 1) hp.ne').const_mul (4*π)).congr_deriv
  unfold W
  ring

theorem W_eq (hs : 0 < s) : W s = L s^2+4*π*L s := by
  have hp := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  unfold W L Osc.scaled Osc.unit
  field_simp
  ring

theorem phase_formula (hs : 0 < s) (A b k : ℝ) :
    phase1 A b k s = k*b*cos (k*s)-4*k/A*driven k s := by
  unfold phase1 driven U V Osc.A Osc.B
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_sub ((kernel.intA hs.le _).const_mul _)
      ((kernel.intB hs.le _).const_mul _),sub_eq_add_neg,← neg_mul,← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro u _
  dsimp only [drive]
  rw [radial_eq,mul_sub,sin_sub,mul_assoc (2:ℝ) k,sin_two_mul,cos_two_mul']
  rw [show cos (k*u)^2 = 1-sin (k*u)^2 by linarith only [sin_sq_add_cos_sq (k*u)]]
  ring

theorem dU (hs : 0 < s) (k : ℝ) : HasDerivAt (U k) (L s*sin (k*s)*cos (k*s)) s := by
  apply (kernel.dA hs (2*k)).congr_deriv
  rw [mul_assoc (2:ℝ) k,sin_two_mul]; ring

theorem dV (hs : 0 < s) (k : ℝ) : HasDerivAt (V k) (L s*sin (k*s)^2) s := by
  apply (kernel.dB hs (2*k)).congr_deriv
  rw [mul_assoc (2:ℝ) k,cos_two_mul']
  rw [show cos (k*s)^2 = 1-sin (k*s)^2 by linarith only [sin_sq_add_cos_sq (k*s)]]
  ring

theorem ddriven (hs : 0 < s) (k : ℝ) :
    HasDerivAt (driven k) (k*(cos (k*s)*U k s+sin (k*s)*V k s)) s := by
  have hh := (hasDerivAt_id' s).const_mul k
  apply ((hh.sin.fun_mul (dU hs k)).fun_sub (hh.cos.fun_mul (dV hs k))).congr_deriv
  ring

theorem quad_eq (hs : 0 < s) (k : ℝ) :
    quad k s = 4*L s*((cos (k*s)^2-sin (k*s)^2)*V k s+2*sin (k*s)*cos (k*s)*U k s) := by
  rw [quad,kernel.Z_eq hs.le,mul_assoc (2:ℝ) k,sin_two_mul,cos_two_mul]
  rw [show 2*cos (k*s)^2-1 = cos (k*s)^2-sin (k*s)^2 by linarith only [sin_sq_add_cos_sq (k*s)]]
  rfl

def X (k s : ℝ) := L s*sin (k*s)

def primitive (A b k s : ℝ) :=
  -6/A^2*X k s^2 - (12*k/A^2+8*k*b/A)*(X k s*cos (k*s)) +
    32*k/A^2*(X k s*driven k s)-64*k^2/A^2*U k s^2-12*k*(4*π)/A^2*U k s

def mode (k s : ℝ) := L s*cos (2*k*s)

theorem dprimitive (hs : 0 < s) (A b k : ℝ) : HasDerivAt (primitive A b k)
    (density1 A b k s - drift A b k*mode k s - 8*k^2/A^2*quad k s) s := by
  have hc := (hasDerivAt_id' s).const_mul k
  have hx : HasDerivAt (X k) _ s := (dL hs).fun_mul hc.sin
  have ht := ((hx.fun_pow 2).const_mul (-6/A^2)).fun_sub
    ((hx.fun_mul hc.cos).const_mul (12*k/A^2+8*k*b/A))
  have hu := ht.fun_add ((hx.fun_mul (ddriven hs k)).const_mul (32*k/A^2))
  apply ((hu.fun_sub (((dU hs k).fun_pow 2).const_mul (64*k^2/A^2))).fun_sub
    ((dU hs k).const_mul (12*k*(4*π)/A^2))).congr_deriv
  rw [density1,phase_formula hs,radial_eq,quad_eq hs,drift,Finite.bMinus,Finite.cMinus,
    mode,mul_assoc (2:ℝ) k,cos_two_mul']
  unfold X driven
  rw [W_eq hs]
  ring

end HawkingRadiation.ReferenceWave.Inner
