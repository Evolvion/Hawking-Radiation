import HawkingRadiation.NearHorizonOptical

/-! # Characterization of the sharp power by the two half-waves

The continuations of the two speeds away from their respective
half-lines and the phase choices have no effect on the formula.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.NearHorizon

open Transfer HawkingRadiation.Uniform Response

variable {g h : ℝ → ℝ} {k b : ℝ} {Y : Solution g k (Ioi t)} {Z : Solution h k (Ioi t)}

theorem outer_eq (hY : Outgoing Y) (hZ : Outgoing Z) (hg : Speed g t)
    (hh : Speed h t) (hk : 0 < k) (hb : t < b)
    (he : EqOn g h (Ioi b)) :
    outerRatio Y b = outerRatio Z b := by
  have hd {x : ℝ} (hx : b < x) : HasDerivAt (waveDet Y Z) 0 x := by
    refine (waveDet_deriv Y Z t_pos (hb.trans hx)).congr_deriv ?_
    rw [waveRate,he hx,sub_self]
    simp
  have hc : ∀ᶠ x in atTop, waveDet Y Z x = waveDet Y Z b := by
    filter_upwards [eventually_ge_atTop b] with x hx
    have hu := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := waveDet Y Z) (f' := fun _ => 0) hx
      (fun _ hw => (waveDet_deriv Y Z t_pos (hb.trans_le hw.1)).continuousAt.continuousWithinAt)
      (fun _ hw => hd hw.1) intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hu
    exact sub_eq_zero.mp hu.symm
  obtain ⟨hl,hr⟩ := outgoing_parts hY hg hk
  obtain ⟨hl',hr'⟩ := outgoing_parts hZ hh hk
  have hu := (hr.mul hl').add (hr'.mul hl)
  rw [mul_zero,add_zero] at hu
  have hz : ‖waveDet Y Z b‖ ≤ 0 := by
    refine ge_of_tendsto hu ?_
    filter_upwards [hc] with x hx
    rw [← hx]
    simpa only [norm_mul,waveDet] using norm_sub_le (rightWave Y x*leftWave Z x)
      (rightWave Z x*leftWave Y x)
  have heq : waveDet Y Z b = 0 := norm_le_zero_iff.mp hz
  have hy := norm_pos_iff.mp (zero_lt_one.trans_le (outer_size hY t_pos hb))
  have hz' := norm_pos_iff.mp (zero_lt_one.trans_le (outer_size hZ t_pos hb))
  rw [outerRatio,outerRatio,div_eq_div_iff hy hz',mul_comm, mul_comm (leftWave Z b)]
  exact (sub_eq_zero.mp heq).symm

theorem wronskian (Y : Solution g k (Ioi t)) (Z : Solution h k (Ioi t)) (x : ℝ) :
    value Y Z x = 1 / Complex.normSq (Y.F x * Z.field x + Y.B x * Z.velocity x) := by
  have he : Y.F x * Z.field x + Y.B x * Z.velocity x = -2*k*Complex.I*mixed Y Z x := by
    unfold Solution.F Solution.B mixed leftWave rightWave
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he,value,Complex.normSq_mul,Complex.normSq_mul,Complex.normSq_I,mul_one,
    Complex.normSq_mul,Complex.normSq_neg,Complex.normSq_ofReal,← sq k,
    show Complex.normSq 2 = 4 by norm_num [Complex.normSq_apply],Complex.normSq_eq_norm_sq]

/-- Form the weighted Wronskian from any outgoing wave on the right and
incoming wave on the left. The wall is at x = t R in thermal units. -/
theorem sharp_match (hk : 0 < k) (hg : Speed g t) (hY : Outgoing Y) (hZ : Incoming Z)
    (ho : ∀ x, wall < x → g x = tailSpeed μ (x/t))
    (hi : ∀ x ∈ Ioo t wall, h x = coreSpeed (x/t)) :
    sharpSpectrum k =
      1 / Complex.normSq (Y.F wall * Z.field wall + Y.B wall * Z.velocity wall) := by
  have hu : EqOn g outer (Ioi wall) := fun x hx =>
    (ho x hx).trans (model_tail hx).symm
  have hv : EqOn h (speed (exterior (show (0:ℝ) < 1 by norm_num))) (Ioo t wall) :=
    fun x hx => (hi x hx).trans (speed_core _ (Ioo_subset_Ioc_self hx)).symm
  rw [← wronskian Y Z,sharpSpectrum,ite_eq_left hk,value_ratio hY hZ t_pos hk wall_gt,
    value_ratio (rightModes.out hk) (leftModes.inc hk) t_pos hk wall_gt,
    outer_eq hY (rightModes.out hk) hg outer_speed hk wall_gt hu,
    inner_eq hZ (leftModes.inc hk) wall_gt hv]

end HawkingRadiation.NearHorizon
