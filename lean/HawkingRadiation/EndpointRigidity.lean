import HawkingRadiation.EndpointRigidityLoss

/-! # Lapse rigidity at both finite endpoints

A nonzero lapse drop in the last t of radial distance would force an
additional phase loss. The loss is bounded uniformly in frequency by
an integrable thermal weight. Saturation of the sharp transmitted
increment therefore forces the drop to vanish.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer Throat

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A μ k : ℝ}

namespace Comparison

variable (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem increment_surplus (hk : 0 < k) (hA : 0 < A) :
    Lower (fun n => (D n k-N n k)/t n - penalty (e n) (t n) (d n) k)
      (Throat.loss k/A) := by
  choose P Q U ho hi hu hd hn using fun n => c.waves.data n k hk
  let a := fun n => t n*ρ n
  have ht := c.scales.positive
  have ha := c.scales.inside
  have hg (n : ℕ) := thermal_speed (e n) (ht n)
  obtain ⟨h,hh,hf⟩ := c.scales.floor
  have hh' := lt_min hh (show 0 < (1:ℝ)/2 by norm_num)
  have hc := thermal_floor_extend ht ha zero_lt_one c.scales.flat hf
  have hN := density_limit ho hu hg hk ha c.model.radius c.scales.flat hh' hc
  have hm := impedance_limit ho hu hg hk ht ha c.scales.cold c.scales.small hh'
    (hc _ (div_pos hh' hk))
  have hre : Tendsto (fun n => |((P n).M (a n)).re| / √(t n)) atTop (𝓝 0) := by
    have hu := hm.sqrt
    rw [sqrt_zero] at hu
    refine tendsto_const_nhds.squeeze hu
      (fun _ => div_nonneg (abs_nonneg _) (sqrt_nonneg _)) ?_
    intro n
    dsimp only
    rw [sqrt_div (Complex.normSq_nonneg _), Complex.normSq_eq_norm_sq, sqrt_sq (norm_nonneg _)]
    exact div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (sqrt_nonneg _)
  have hco := (hre.const_sub 1).mul hN
  rw [sub_zero,mul_one] at hco
  have herr := (((hre.add hm).add ((c.scales.cold.const_mul (2*k^2)).mul hN)).mul hN).neg
  rw [mul_zero,zero_mul,add_zero,add_zero,zero_mul,neg_zero] at herr
  have hs := c.scales.orbit.incoming_surplus c.scales.flight Q hi hk hA
  have hl := (hs.mul_tendsto hco zero_lt_one).add_error herr
  rw [mul_one] at hl
  apply hl.mono
  filter_upwards [hco.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num)] with n hhalf
  rw [hd n, hn n]
  have hw := (penalty_mem (e n) (ht n) (c.scales.orbit.d_gt n) k).1
  unfold a at *
  linarith only [(ho n).replacement (hi n) (ht n) hk (ha n),
    mul_le_mul_of_nonneg_left hhalf.le hw]

/-- Equality in the integrated bound removes the full extra window.
There is no uniform-in-frequency wave approximation in this step. -/
theorem penalty_limit (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => ∫ k in Ioi 0, penalty (e n) (t n) (d n) k * weight k)
      atTop (𝓝 0) := by
  have hA := (c.equality (Eventually.of_forall fun _ => le_rfl) he).2
  have ha : 0 < A := by rw [hA]; exact AStar_pos
  let F := fun n => increment (t n) (D n) (N n)
  let B := fun n k => penalty (e n) (t n) (d n) k * weight k
  let L := fun k => Throat.loss k/A * weight k
  let E := fun n k => |F n k - L k|
  let P := fun n k => max (B n k - E n k) 0
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    increment_integrable (c.waves.sphere n) (c.waves.wall n) _
  have hb (n : ℕ) : IntegrableOn (B n) (Ioi 0) :=
    penalty_integrable (e n) (c.scales.positive n) (c.scales.orbit.d_gt n)
  have hj : IntegrableOn L (Ioi 0) := by
    unfold L
    simp_rw [div_mul_eq_mul_div]
    exact loss_weight_integrable.div_const _
  have hu (n : ℕ) : IntegrableOn (E n) (Ioi 0) := ((hi n).sub hj).abs
  have hp (n : ℕ) : IntegrableOn (P n) (Ioi 0) :=
    ((hb n).sub (hu n)).sup (integrable_zero _ _ _)
  have hbound (n : ℕ) (k : ℝ) (hk : 0 < k) : B n k ∈ Icc 0 (weight k) := by
    have hm := penalty_mem (e n) (c.scales.positive n) (c.scales.orbit.d_gt n) k
    exact ⟨mul_nonneg hm.1 (weight_pos hk).le,mul_le_of_le_one_left (weight_pos hk).le hm.2⟩
  have ht : Tendsto (fun n => ∫ k in Ioi 0, P n k) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence weight (fun n => (hp n).aestronglyMeasurable)
      weight_integrable ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      rw [norm_of_nonneg (show 0 ≤ P n k from le_max_right _ _)]
      exact max_le ((sub_le_self _ (abs_nonneg _)).trans (hbound n k hk).2) (weight_pos hk).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      apply tendsto_order.mpr
      refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_right _ _),?_⟩
      intro y hy
      have hh := (c.increment_surplus hk ha).mul_nonneg (weight_pos hk).le
      filter_upwards [hh (L k - y) (sub_lt_self _ hy)] with n hn
      apply max_lt _ hy
      have hh' : L k-y < F n k - B n k := by
        unfold F B increment
        rw [← sub_mul]
        exact hn
      exact (sub_le_sub_left (le_abs_self (F n k-L k)) (B n k)).trans_lt (by linarith)
  rw [integral_zero] at ht
  have hw := ht.add (c.throat_rigidity he)
  rw [zero_add] at hw
  refine tendsto_const_nhds.squeeze hw (fun n => ?_) ?_
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact (hbound n k hk).1
  intro n
  change (∫ k in Ioi 0, B n k) ≤ (∫ k in Ioi 0, P n k) + ∫ k in Ioi 0, E n k
  rw [← integral_add (hp n) (hu n)]
  exact integral_mono (hb n) ((hp n).add (hu n)) fun k =>
    sub_le_iff_le_add.mp (le_max_left _ _)

theorem moving_lapse (he : Tendsto (slope e (luminosity ∘ D)) atTop (𝓝 sigmaStar)) :
    Tendsto (fun n => (e n).A (1+t n)) atTop (𝓝 AStar) := by
  have ha := c.scales.orbit.lapse
  rw [(c.equality (Eventually.of_forall fun _ => le_rfl) he).2] at ha
  have hb : 0 < bandWeight/72000000 := div_pos bandWeight_pos (by norm_num)
  have ht := (c.penalty_limit he).div_const (bandWeight/72000000)
  rw [zero_div] at ht
  have hu := ha.sub ht
  rw [sub_zero] at hu
  refine hu.squeeze' ha ?_ ?_
  · filter_upwards [c.scales.orbit.window_inside, c.scales.cold.eventually_lt_const zero_lt_one]
      with n hn hn'
    have h := penalty_lower (e n) (c.scales.positive n) hn'.le (c.scales.orbit.scale n) hn
    rw [sub_le_comm, le_div_iff₀ hb, mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le).trans h
  · filter_upwards [c.scales.orbit.window_inside] with n hn
    have hp := c.scales.positive n
    exact (e n).lapse_mono (mem_Ici.mpr (show 1 ≤ 1+t n by linarith))
      (mem_Ici.mpr (c.scales.orbit.d_gt n).le) (by linarith)

/-- Both lapse hypotheses needed by the finite endpoint comparison
follow from equality of any dominating power at the sharp slope. -/
theorem endpoint_lower {P : ℕ → ℝ} {r : ℝ} (hr : 60 ≤ r)
    (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n)
    (he : Tendsto (slope e P) atTop (𝓝 sigmaStar)) :
    Lower (fun n => (slack lStar ((e n).Mg r) ((e n).A (101/100)) +
      (e n).τ/(2*(e n).A (101/100))) / t n) 0 :=
  HawkingRadiation.endpoint_lower hr c.scales.cold c.scales.orbit.scale
    (c.moving_lapse (c.spherical_limit hp he)) (c.fixed_lapse (c.spherical_limit hp he))

end Comparison

end HawkingRadiation
