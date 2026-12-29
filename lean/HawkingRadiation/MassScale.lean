import HawkingRadiation.Chosen

/-! # A bounded slope bounds the visible mass

Use the signed replacement inequality before taking a limit. Its
two errors are small relative to t M, even when M is unbounded.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Chosen

open Transfer Transfer.Negligible Support

variable {e : ℕ → Exterior} {t B ρ : ℕ → ℝ} {D N Ns : ℕ → ℝ → ℝ}
  (c : Chosen e t B ρ D N Ns)

include c

theorem finite_estimate (n : ℕ) :
    (luminosity (Ns n)-1)/(t n*(e n).Mg (ρ n)) -
    ((t n*ρ n)^2/(t n*(e n).Mg (ρ n)) * (highConstant (5/6) * Spectrum.meanSquare +
      lowFactor (5/6)) + 2*poleFactor*((t n*ρ n)/((t n*(e n).Mg (ρ n))*B n^4))) ≤
    (luminosity (D n)-1)/(t n*(e n).Mg (ρ n)) := by
  have hc := c.cut n
  have hi := increment_integrable (c.waves.sphere n) (c.waves.wall n) (t n)
  have he := estimate (thermal_speed _ hc.scale) hc.scale hc.above hc.before hc.unit
    (by norm_num : (0:ℝ) < 5/6) (by norm_num) hc.speed
    (c.data n).waves hi.aestronglyMeasurable (c.data n).diag
  have hj : (∫ k in Ioi 0, -increment (t n) (D n) (N n) k) ≤
      ∫ k in Ioi 0, max (-increment (t n) (D n) (N n) k) 0 :=
    integral_mono hi.neg (hi.neg.sup (integrable_zero _ _ _)) fun _ => le_max_left _ _
  rw [integral_neg, increment_integral (c.waves.sphere n) (c.waves.wall n)] at hj
  have hm := zero_lt_one.trans_le hc.mass
  have hh := div_le_div_of_nonneg_right (hj.trans he) hm.le
  have ho := div_le_div_of_nonneg_right (c.order n) hc.pos.le
  simp only [div_eq_mul_inv, mul_inv_rev] at hh ho ⊢
  linarith only [hh,ho]

theorem scaled_cost :
    Lower (fun n => (luminosity (D n)-1)/(t n*(e n).Mg (ρ n))) seriesMoment := by
  have hl := c.rescaled.cost
  rw [mul_one] at hl
  have he := (c.ratio.mul_const (highConstant (5/6) * Spectrum.meanSquare +
    lowFactor (5/6))).add (c.far.const_mul (2*poleFactor))
  have hh := hl.sub he
  rw [zero_mul,mul_zero,add_zero,sub_zero] at hh
  apply (Lower.of_tendsto hh).mono
  filter_upwards with n
  simpa only [luminosity_integral] using c.finite_estimate n

/-- This is a bound at the selected radius, with no control on matter
that may have escaped to larger scales. -/
theorem mass_limit {K : ℝ} (h : ∀ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ K) :
    ∃ (μ : ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => (e (φ n)).Mg (ρ (φ n))) atTop (𝓝 μ) := by
  have hm := half_pos moment_pos
  have hb : ∀ᶠ n in atTop, (e n).Mg (ρ n) ∈ Icc 1 (K*(4*π)/(seriesMoment/2)) := by
    filter_upwards [h,c.scaled_cost _ (half_lt_self moment_pos)] with n hn hn'
    rw [slope, Function.comp_apply, div_le_iff₀ (e n).temperature.1,
      (c.family.radiation n).scale] at hn
    rw [lt_div_iff₀ (c.cut n).pos] at hn'
    refine ⟨(c.cut n).mass,(le_div_iff₀ hm).mpr
      (le_of_mul_le_mul_right ?_ (c.cut n).scale)⟩
    linarith only [hn,hn']
  obtain ⟨μ,_,φ,hφ,hp⟩ := isCompact_Icc.tendsto_subseq' hb.frequently
  exact ⟨μ,φ,hφ,hp⟩

end HawkingRadiation.Chosen
