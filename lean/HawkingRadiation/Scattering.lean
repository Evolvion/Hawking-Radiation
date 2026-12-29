import HawkingRadiation.WallDisk

/-!
# Energy of the reflecting solution

We identify the energy at infinity with the reciprocal wall density,
then isolate the positive term in a Schwarzschild comparison exterior.
Here m is twice the comparison mass in thermal units.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

variable {g : ℝ → ℝ} {k a b t m r : ℝ}
  {w : Wave g k (Ioi t)} {P : Solution g k (Ioi t)}

namespace Outgoing

/-- The outgoing real pair is a fundamental system at every positive radius. -/
theorem expand (ho : Outgoing P) (ht : 0 ≤ t) (ha : t < a)
    (w : Wave g k (Ioi t)) (hr : t < r) :
    let z := P.mix (w.wronskian P.im a) (P.re.wronskian w a)
    w.u r = z.u r ∧ w.v r = z.v r := by
  have he := ho.area ht ha
  simp only [wedge, Solution.field, Solution.velocity] at he
  apply Wave.eq_of_data _ _ (convex_Ioi t) (Ioi_subset_Ioi ht) ha hr
  · simp only [Solution.mix, Wave.combine, Wave.wronskian]
    linear_combination -(w.u a) * he
  · simp only [Solution.mix, Wave.combine, Wave.wronskian]
    linear_combination -(w.v a) * he

theorem reflecting_energy (ho : Outgoing P) (hw : Reflecting w a) (ht : 0 ≤ t)
    (ha : t < a) : Tendsto (fun r => k ^ 2 * w.freeEnergy r) atTop (𝓝 (P.N a)⁻¹) := by
  have h := (ho.mix_tendsto (w.wronskian P.im a) (P.re.wronskian w a)).const_mul (k ^ 2)
  have he : k ^ 2 * (w.wronskian P.im a ^ 2 + P.re.wronskian w a ^ 2) = (P.N a)⁻¹ := by
    rw [Solution.N, one_div, inv_inv, Solution.F, Complex.normSq_mul, Complex.normSq_neg, Complex.normSq_ofReal]
    simp only [Complex.normSq_apply, Solution.velocity, Wave.wronskian,
      hw.1, hw.2]
    ring
  rw [he] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop t] with r hr
  obtain ⟨hu, hv⟩ := ho.expand ht ha w hr
  simp only [Wave.freeEnergy, Wave.Y, Wave.Z, hu, hv]

end Outgoing

def schwarzschild (m r : ℝ) : ℝ := 1 - m / r

namespace Schwarzschild

theorem speed (hm : 0 ≤ m) : Speed (schwarzschild m) m := by
  have hd {x : ℝ} (hx : m < x) :
      HasDerivAt (schwarzschild m) (m / x ^ 2) x := by
    have hx₀ := hm.trans_lt hx
    refine (((hasDerivAt_const x m).fun_div (hasDerivAt_id' x) hx₀.ne').const_sub
      1).congr_deriv ?_
    ring
  refine ⟨hm, ?_, ?_, fun {_} hx => (hd hx).differentiableAt, ?_⟩
  · intro x hx
    exact sub_pos.mpr ((div_lt_one (hm.trans_lt hx)).mpr hx)
  · intro x hx
    exact sub_le_self _ (div_nonneg hm (hm.trans_lt hx).le)
  · intro x hx
    rw [(hd hx).deriv]
    have hx₀ := hm.trans_lt hx
    field_simp
    exact hx.le

theorem deriv_speed (hm : 0 ≤ m) (hr : m < r) :
    deriv (schwarzschild m) r = m / r ^ 2 := by
  have h := ((hasDerivAt_const r m).fun_div (hasDerivAt_id' r)
    (hm.trans_lt hr).ne').const_sub 1
  change deriv (fun x => 1 - m / x) r = _
  rw [h.deriv]
  ring

variable (w₀ : Wave (schwarzschild m) k (Ioi m))

def weight (r : ℝ) : ℝ := (3 - 4 * m / r) * (1 - w₀.u r ^ 2) / r ^ 2

def adjusted (r : ℝ) : ℝ :=
  k ^ 2 * w₀.freeEnergy r - schwarzschild m r ^ 2 +
    m * schwarzschild m r / r * (1 - w₀.u r ^ 2)

/-- The signed derivative carries the entire positive comparison term. -/
theorem dadjusted (hm : 0 ≤ m) (hk : 0 < k) (hr : m < r) :
    HasDerivAt (adjusted w₀) (-m * weight w₀ r) r := by
  have hg := speed hm
  have hd := (hg.diff hr).hasDerivAt
  have hr₀ := hm.trans_lt hr
  refine ((((w₀.dfreeEnergy hg hk hr).const_mul (k ^ 2)).fun_sub (hd.fun_pow 2)).fun_add
    (((hd.const_mul m).fun_div (hasDerivAt_id' r) hr₀.ne').fun_mul
      (((w₀.du hr).fun_pow 2).const_sub 1))).congr_deriv ?_
  have hp := hg.pos hr
  rw [deriv_speed hm hr]
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  unfold Wave.Y Wave.Z weight
  field_simp
  unfold schwarzschild
  field_simp
  ring

theorem weight_nonneg (hw : Reflecting w₀ a) (hm : 0 ≤ m) (ha : m < a)
    (hs : 4 * m ≤ 3 * a) (hr : a ≤ r) : 0 ≤ weight w₀ r := by
  have hr₀ := (hm.trans_lt ha).trans_le hr
  have h₁ : 4 * m / r ≤ 3 := (div_le_iff₀ hr₀).mpr (by linarith)
  have h₂ : w₀.u r ^ 2 ≤ 1 :=
    (le_add_of_nonneg_right (sq_nonneg _)).trans (hw.field_le_one (speed hm) ha hr)
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)) (sq_nonneg _)

theorem weight_continuous (hm : 0 ≤ m) (ha : m < a) :
    ContinuousOn (weight w₀) (Ici a) := by
  intro x hx
  have hx₀ := hm.trans_lt (ha.trans_le hx)
  have hu := (w₀.du (ha.trans_le hx)).continuousAt
  apply ContinuousAt.continuousWithinAt
  unfold weight
  fun_prop (disch := positivity)

theorem adjusted_at_wall (hw : Reflecting w₀ a) (hk : 0 < k) :
    adjusted w₀ a = (k * a) ^ 2 := by
  unfold adjusted Wave.freeEnergy Wave.Y Wave.Z
  rw [hw.1, hw.2]
  field_simp
  ring

theorem energy_formula (hw : Reflecting w₀ a) (hm : 0 ≤ m) (hk : 0 < k)
    (ha : m < a) (hab : a ≤ b) :
    k ^ 2 * w₀.freeEnergy b = (k * a) ^ 2 + schwarzschild m b ^ 2 -
      m * schwarzschild m b / b * (1 - w₀.u b ^ 2) -
      m * ∫ r in a..b, weight w₀ r := by
  have hi := (continuousOn_const (c := -m)).mul
    ((weight_continuous w₀ hm ha).mono (show Icc a b ⊆ Ici a from Icc_subset_Ici_self))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (f := adjusted w₀)
    (fun _ hx => (dadjusted w₀ hm hk (ha.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => dadjusted w₀ hm hk (ha.trans hx.1))
    (hi.intervalIntegrable_of_Icc hab (μ := volume))
  rw [intervalIntegral.integral_const_mul, adjusted_at_wall w₀ hw hk] at he
  unfold adjusted at he
  linarith

theorem adjusted_tendsto {ψ : Solution (schwarzschild m) k (Ioi m)}
    (hw : Reflecting w₀ a) (ho : Outgoing ψ) (hm : 0 ≤ m) (ha : m < a) :
    Tendsto (adjusted w₀) atTop (𝓝 ((ψ.N a)⁻¹ - 1)) := by
  have ht : Tendsto (fun r : ℝ => m / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using
      (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul m
  have hg : Tendsto (schwarzschild m) atTop (𝓝 1) := by
    simpa only [sub_zero] using! ht.const_sub 1
  have hs : Tendsto (fun r => m * schwarzschild m r / r * (1 - w₀.u r ^ 2)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
    · filter_upwards [eventually_ge_atTop a] with r hr
      have hr₀ := (hm.trans_lt ha).trans_le hr
      have hg₀ := (speed hm).pos (ha.trans_le hr)
      have hu : 0 ≤ 1 - w₀.u r ^ 2 := by
        nlinarith [hw.field_le_one (speed hm) ha hr, sq_nonneg (w₀.v r)]
      positivity
    · filter_upwards [eventually_ge_atTop a] with r hr
      have hr₀ := (hm.trans_lt ha).trans_le hr
      have hg₀ := (speed hm).pos (ha.trans_le hr)
      exact (mul_le_of_le_one_right (by positivity)
        (sub_le_self 1 (sq_nonneg _))).trans (div_le_div_of_nonneg_right
          (mul_le_of_le_one_right hm ((speed hm).le (ha.trans_le hr))) hr₀.le)
  have he := ((ho.reflecting_energy hw hm ha).sub (hg.pow 2)).add hs
  rw [one_pow, add_zero] at he
  exact he

/-- Exact limiting wall identity, with no small-mass expansion. -/
theorem inverse_density {ψ : Solution (schwarzschild m) k (Ioi m)}
    (hw : Reflecting w₀ a) (ho : Outgoing ψ) (hm : 0 ≤ m) (hk : 0 < k)
    (ha : m < a) (hs : 4 * m ≤ 3 * a) :
    (ψ.N a)⁻¹ = 1 + (k * a) ^ 2 - m * ∫ r in Ioi a, weight w₀ r := by
  have hd (x : ℝ) (hx : m < x) :
      HasDerivAt (fun r => -adjusted w₀ r) (m * weight w₀ x) x := by
    simpa only [neg_mul, neg_neg] using! (dadjusted w₀ hm hk hx).neg
  have he := integral_Ioi_of_hasDerivAt_of_nonneg (g' := fun x => m * weight w₀ x)
    (hd a ha).continuousAt.continuousWithinAt (fun x hx => hd x (ha.trans hx))
    (fun _ hx => mul_nonneg hm (weight_nonneg w₀ hw hm ha hs (le_of_lt hx)))
    (adjusted_tendsto w₀ hw ho hm ha).neg
  rw [integral_const_mul, adjusted_at_wall w₀ hw hk] at he
  linarith

theorem density_lower {ψ : Solution (schwarzschild m) k (Ioi m)}
    (hw : Reflecting w₀ a) (ho : Outgoing ψ) (hm : 0 ≤ m) (hk : 0 < k)
    (ha : m < a) (hs : 4 * m ≤ 3 * a) :
    m * (∫ r in Ioi a, weight w₀ r) - (k * a) ^ 2 ≤ ψ.N a - 1 := by
  have hp := ho.N_pos hm hk ha
  have he := inverse_density w₀ hw ho hm hk ha hs
  have h₁ : 2 ≤ ψ.N a + (ψ.N a)⁻¹ := by
    field_simp
    nlinarith [sq_nonneg (ψ.N a - 1)]
  linarith

theorem flat_density {wF : Wave (schwarzschild 0) k (Ioi 0)}
    {ψ : Solution (schwarzschild 0) k (Ioi 0)}
    (hw : Reflecting wF a) (ho : Outgoing ψ) (hk : 0 < k) (ha : 0 < a) :
    ψ.N a = 1 / (1 + (k * a) ^ 2) := by
  have he := inverse_density wF hw ho le_rfl hk ha (by linarith)
  simpa only [zero_mul, sub_zero, inv_inv, one_div] using congrArg Inv.inv he

end Schwarzschild

end HawkingRadiation.Transfer
