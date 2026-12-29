import HawkingRadiation.TransitionEnds
import HawkingRadiation.TransitionInner

/-! # A radial derivative without any choice of phase -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

/-- The factor containing both reflections in the incident amplitude. -/
def correction (p q : ℂ) := p*q/(1-p*q)

def kernel (k t : ℝ) (p q : ℂ) :=
  4*k*transmission k t p q*(Complex.I*correction p q).re

def response (P : Solution g k (Ioi t)) (Y : Solution h k (Ioi t)) (r : ℝ) :=
  kernel k t (outerRatio P r) (innerRatio Y r)

theorem correction_eq (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hr : t < r) :
    correction (outerRatio P r) (innerRatio Y r) =
      leftWave P r * rightWave Y r / mixed P Y r := by
  have hp := norm_pos_iff.mp (zero_lt_one.trans_le (outer_size ho ht hr))
  have hq := norm_pos_iff.mp (ht.trans_le (inner_size hi ht hr).1)
  rw [correction,mixed_factor ho hi ht hr,← div_div_eq_mul_div]
  unfold outerRatio innerRatio
  field_simp

theorem mixed_deriv (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hr : t < r) :
    HasDerivAt (mixed P Y)
      (-Complex.I * k * ((1/h r - 1/g r:ℝ):ℂ) *
        (1+2*correction (outerRatio P r) (innerRatio Y r)) * mixed P Y r) r := by
  have he : mixed P Y = waveDet P Y := by
    funext x
    rw [mixed,waveDet,mul_comm (leftWave P x)]
  rw [he]
  refine (waveDet_deriv P Y ht hr).congr_deriv ?_
  rw [← he,correction_eq ho hi ht hr]
  have hn := mixed_ne ho hi ht hr
  rw [mul_assoc _ (1+2*_) (mixed P Y r),add_mul,mul_assoc (2:ℂ),div_mul_cancel₀ _ hn]
  unfold waveRate mixed
  push_cast
  ring

private theorem modulus_deriv {z : ℝ → ℂ} {m : ℝ} {a : ℂ}
    (hd : HasDerivAt z (-Complex.I * m * (1+2*a)*z r) r) :
    HasDerivAt (fun x => ‖z x‖^2) (-4*m*(Complex.I*a).re*‖z r‖^2) r := by
  refine hd.norm_sq.congr_deriv ?_
  simp [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  ring

theorem value_deriv (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hk : 0 < k)
    (hr : t < r) :
    HasDerivAt (value P Y) ((1/h r - 1/g r) * response P Y r) r := by
  have hd := mixed_deriv ho hi ht hr
  rw [mul_assoc (-Complex.I) (k:ℂ),← Complex.ofReal_mul] at hd
  have hp := ht.trans_le (mixed_lower ho hi ht hr)
  have he := (modulus_deriv hd).const_mul (4*k^2)
  refine ((hasDerivAt_const r (1:ℝ)).div he (by positivity)).congr_deriv ?_
  rw [response,kernel,← value_ratio ho hi ht hk hr, value]
  field_simp
  ring

end HawkingRadiation.Response
