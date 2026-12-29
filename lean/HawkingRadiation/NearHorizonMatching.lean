import HawkingRadiation.NearHorizonTail
import HawkingRadiation.TransitionModes

/-! # Exact matching at the jump

The inner ratio is independent of every continuation of the speed
past the matching sphere. The outer ratio only uses the opposite
side of that sphere.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.NearHorizon

open Transfer HawkingRadiation.Uniform Response

variable {g h : ℝ → ℝ} {k b : ℝ} {Y : Solution g k (Ioi t)} {Z : Solution h k (Ioi t)}

theorem inner_eq (hY : Incoming Y) (hZ : Incoming Z) (hb : t < b)
    (he : EqOn g h (Ioo t b)) :
    innerRatio Y b = innerRatio Z b := by
  have hd {x : ℝ} (hx : x ∈ Ioo t b) : HasDerivAt (waveDet Y Z) 0 x := by
    refine (waveDet_deriv Y Z t_pos hx.1).congr_deriv ?_
    rw [waveRate,he hx,sub_self]
    simp
  have hc : ∀ᶠ x in 𝓝[>] t, waveDet Y Z x = waveDet Y Z b := by
    filter_upwards [Ioo_mem_nhdsGT hb] with x hx
    have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := waveDet Y Z) (f' := fun _ => 0) hx.2.le
      (fun _ hu => (waveDet_deriv Y Z t_pos (hx.1.trans_le hu.1)).continuousAt.continuousWithinAt)
      (fun _ hu => hd ⟨hx.1.trans hu.1,hu.2⟩) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  obtain ⟨hl,hr⟩ := incoming_parts hY t_pos
  obtain ⟨hl',hr'⟩ := incoming_parts hZ t_pos
  have hh := (hr.mul hl').add (hr'.mul hl)
  rw [zero_mul,add_zero] at hh
  have hz : ‖waveDet Y Z b‖ ≤ 0 := by
    refine ge_of_tendsto hh ?_
    filter_upwards [hc] with x hx
    rw [← hx]
    simpa only [norm_mul,waveDet] using norm_sub_le (rightWave Y x*leftWave Z x)
      (rightWave Z x*leftWave Y x)
  have heq : waveDet Y Z b = 0 := norm_le_zero_iff.mp hz
  have hy := norm_pos_iff.mp (t_pos.trans_le (inner_size hY t_pos hb).1)
  have hz' := norm_pos_iff.mp (t_pos.trans_le (inner_size hZ t_pos hb).1)
  rw [innerRatio,innerRatio,div_eq_div_iff hy hz']
  exact sub_eq_zero.mp heq

def speed (e : Exterior) := thermal e t
def modes (e : Exterior) : Modes (speed e) t := Modes.select (thermal_speed e t_pos) t_pos
def rightModes : Modes outer t := Modes.select outer_speed t_pos
def leftModes := modes (exterior (show (0:ℝ) < 1 by norm_num))

/-- The two wave data are evaluated at a single sphere. -/
def sharpSpectrum (k : ℝ) :=
  if 0 < k then value (rightModes.outer k) (leftModes.inner k) wall else 0

def sharpPower := luminosity sharpSpectrum

theorem sharp_bounds (hk : 0 < k) : sharpSpectrum k ∈ Ioc (0:ℝ) (1/(4*k^2*t^2)) := by
  rw [sharpSpectrum,ite_eq_left hk]
  exact value_bounds (rightModes.out hk) (leftModes.inc hk) t_pos hk wall_gt

theorem speed_core {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx : x ∈ Ioc t wall) :
    speed (exterior hε) x = coreSpeed (x/t) := by
  have hh : x/t ∈ Icc (1:ℝ) R :=
    ⟨((one_lt_div t_pos).mpr hx.1).le,(div_le_iff₀ t_pos).mpr
      (by rw [mul_comm]; exact hx.2)⟩
  have hs := core hε hh
  rw [speed,thermal,Exterior.g,hs.1,hs.2.1,coreSpeed]

theorem match_core {ε : ℝ} (hε : 0 < ε) (hk : 0 < k) :
    value (rightModes.outer k) ((modes (exterior hε)).inner k) wall = sharpSpectrum k := by
  have hi := (modes (exterior hε)).inc hk
  have hj := leftModes.inc hk
  have he : EqOn (speed (exterior hε)) (speed (exterior (show (0:ℝ) < 1 by norm_num)))
      (Ioo t wall) := by
    intro x hx
    rw [speed_core hε (Ioo_subset_Ioc_self hx),speed_core _ (Ioo_subset_Ioc_self hx)]
  rw [sharpSpectrum,ite_eq_left hk,value_ratio (rightModes.out hk) hi t_pos hk wall_gt,
    value_ratio (rightModes.out hk) hj t_pos hk wall_gt,inner_eq hi hj wall_gt he]

theorem spectrum_eq {e : Exterior} (he : e.τ = τ) (hk : 0 < k) :
    exteriorSpectrum e k = ((modes e).outer k).D ((modes e).inner k) wall := by
  have hh : PhysicalSpectrum (speed e) t (exteriorSpectrum e) := by
    have h := exteriorSpectrum_physical e
    rw [show horizonScale e = t from by rw [horizonScale,he,t]] at h
    exact h
  exact hh.eq_wave (modes e).speed t_pos hk ((modes e).out hk) ((modes e).inc hk) wall_gt

end HawkingRadiation.NearHorizon
