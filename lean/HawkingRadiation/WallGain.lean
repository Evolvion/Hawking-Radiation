import HawkingRadiation.WallGainEstimate

/-!
# A cubic lower bound for the Schwarzschild reflecting-wall spectrum

After rescaling to unit frequency, combine the polynomial flux barriers
on the prefix with the adjusted energy bound on the tail. This replaces
frequency subdivisions by a single pointwise estimate.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer

namespace Gain

variable {a k : ℝ} (w : Wave (schwarzschild (0.65*a)) k (Ioi (0.65*a)))

theorem scale_speed (a k z : ℝ) :
    schwarzschild (0.65*(k*a)) z = schwarzschild (0.65*a) (z/k) := by
  unfold schwarzschild
  rw [div_div_eq_mul_div]
  ring

def scaled (hk : 0 < k) :
    Wave (schwarzschild (0.65*(k*a))) 1 (Ioi (0.65*(k*a))) where
  u z := w.u (z/k)
  v z := w.v (z/k)
  du := by
    intro z hz
    have hz' : 0.65*a < z/k := (lt_div_iff₀ hk).mpr (by
      change 0.65*(k*a) < z at hz
      linarith)
    refine ((w.du hz').scomp z ((hasDerivAt_id' z).div_const k)).congr_deriv ?_
    rw [scale_speed, smul_eq_mul]
    field_simp
  dflux := by
    intro z hz
    have hz' : 0.65*a < z/k := (lt_div_iff₀ hk).mpr (by
      change 0.65*(k*a) < z at hz
      linarith)
    have hd := ((w.dflux hz').scomp z ((hasDerivAt_id' z).div_const k)).const_mul (k^2)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards with r
      simp only [Function.comp_apply]
      field_simp
    · rw [scale_speed, smul_eq_mul]
      field_simp

theorem scaled_wall (hw : Reflecting w a) (hk : 0 < k) :
    Reflecting (scaled w hk) (k*a) := by
  simpa only [Reflecting, scaled, mul_div_cancel_left₀ _ hk.ne'] using hw

theorem scaled_limit {P : Solution (schwarzschild (0.65*a)) k (Ioi (0.65*a))}
    (ha : 0 < a) (hk : 0 < k) (hw : Reflecting w a) (ho : Outgoing P) :
    Tendsto (Schwarzschild.adjusted (scaled w hk)) atTop (𝓝 ((P.N a)⁻¹ - 1)) := by
  have hh := Schwarzschild.adjusted_tendsto w hw ho (by positivity) (by linarith)
  apply (hh.comp (tendsto_id.atTop_div_const hk)).congr'
  filter_upwards [eventually_gt_atTop 0] with r hr
  simp only [Function.comp_apply, id_eq, Schwarzschild.adjusted, Wave.freeEnergy, Wave.Y, Wave.Z,
    scaled, scale_speed]
  field_simp

theorem lower {x N : ℝ} {w₁ : Wave (schwarzschild (0.65*x)) 1 (Ioi (0.65*x))}
    (hx : 0 < x) (hN : 0 < N) (hw : Reflecting w₁ x)
    (hl : Tendsto (Schwarzschild.adjusted w₁) atTop (𝓝 (N⁻¹ - 1))) :
    target x ≤ N := by
  rcases le_or_gt (target x) 0 with h | h
  · exact h.trans hN.le
  have hx' := small_of_pos h
  have hx'' : x ≤ 7/5 := by linarith
  have hu : N⁻¹ ≤ estimate x (prefixArea x (7/5)) := by
    have hh := adjusted_tail hx hw hx'' (adjusted_prefix hx hw hx'') hl
    unfold estimate
    linarith only [hh]
  rw [← div_le_one hN, div_eq_mul_inv]
  exact (mul_le_mul_of_nonneg_left
    (hu.trans (estimate_anti hx hx' (candidate_le hx hx'))) h.le).trans (certificate hx hx')

end Gain

/-- Uniform in wall radius and frequency. The constant 0.65 is the mass
ratio in the definition of `gainSpectrum`. -/
theorem gain_lower {a k : ℝ} (ha : 0 < a) (hk : 0 < k) :
    1 + 1.95*(k*a) + 4.5*(k*a)^2 - 12.5*(k*a)^3 ≤ gainSpectrum a k := by
  have hs := gain_data ha
  obtain ⟨P,ho,he⟩ := hs.waves k hk
  obtain ⟨w,hw⟩ := hs.reflect_wave k
  rw [he]
  exact Gain.lower (mul_pos hk ha) (ho.N_pos hs.speed.start hk hs.start)
    (Gain.scaled_wall w hw hk) (Gain.scaled_limit w ha hk hw ho)

end HawkingRadiation.Uniform.ColdWall
