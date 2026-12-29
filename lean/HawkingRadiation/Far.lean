import HawkingRadiation.FarWall
import HawkingRadiation.FirstOrder
import HawkingRadiation.NegligiblePoint

/-!
# The wall comparison at visible-mass equality

If each fixed thermal radius sees asymptotically the same optical mass
as the moving wall, the negative part of the true-minus-model increment
converges to zero in L¹. The same estimate at B = 1 gives the majorant
for all frequencies, including the two endpoints.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

namespace Transfer.Far

theorem comparison_nonneg {k B h : ℝ} (hk : 0 < k) (hB : 0 < B) (hh : 0 < h) :
    0 ≤ comparison h k B := by unfold comparison driveBound; positivity

theorem farFactor_nonneg {k B : ℝ} (hk : 0 < k) (hB : 0 < B) :
    0 ≤ farFactor k B := by unfold farFactor; positivity

theorem comparison_integrable (h : ℝ) :
    IntegrableOn (fun k => comparison h k 1 * weight k) (Ioi 0) := by
  have he : (fun k => comparison h k 1 * weight k) = fun k =>
      2 * weight k + 2 * (k ^ 1 * weight k) +
      (4 / h ^ 3 + 2 / h ^ 2) * (k ^ 2 * weight k) +
      (8 / h ^ 3 + 2 / h ^ 2) * (k ^ 3 * weight k) +
      8 / h ^ 3 * (k ^ 4 * weight k) := by
    funext k
    unfold comparison driveBound
    ring
  rw [he]
  exact ((((weight_integrable.const_mul _).add ((weight_moment 1).const_mul _)).add
    ((weight_moment 2).const_mul _)).add ((weight_moment 3).const_mul _)).add
      ((weight_moment 4).const_mul _)

theorem farFactor_integrable :
    IntegrableOn (fun k => farFactor k 1 * weight k) (Ioi 0) := by
  have hc : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have hm : Measurable (fun k => farFactor k 1) := by unfold farFactor; measurability
  apply Integrable.mono' ((Integrable.add weight_integrable hc.integrableOn).const_mul 220)
    (hm.aestronglyMeasurable.mul weight_integrable.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk₀ : 0 < k := hk
  have hw := weight_pos hk₀
  rw [Pi.mul_apply, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (farFactor_nonneg hk zero_lt_one) hw.le)]
  simp only [Pi.add_apply, farFactor, mul_one]
  rcases le_total k 1 with hl | hl
  · rw [indicator_of_mem (show k ∈ Ioc (0:ℝ) 1 from ⟨hk, hl⟩)]
    refine (mul_le_mul_of_nonneg_left (Negligible.weight_le hk) (by positivity)).trans ?_
    have he : (12 + 8 / k + 200 / k ^ 2) * k ^ 2 = 12 * k ^ 2 + 8 * k + 200 := by
      field_simp
    rw [he]
    nlinarith
  · have h₁ : 8 / k ≤ 8 := div_le_self (by norm_num) hl
    have h₂ : 200 / k ^ 2 ≤ 200 := div_le_self (by norm_num) (one_le_pow₀ hl)
    have h₃ : 0 ≤ (Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ)) k :=
      indicator_nonneg (fun _ _ => zero_le_one) _
    exact (mul_le_mul_of_nonneg_right (show 12 + 8 / k + 200 / k ^ 2 ≤ 220 by linarith)
      hw.le).trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₃) (by norm_num))

def cap (h μ k : ℝ) := (4 * comparison h k 1 + farFactor k 1) * (μ + 1) * weight k

theorem cap_integrable (h μ : ℝ) : IntegrableOn (cap h μ) (Ioi 0) := by
  have he : cap h μ = fun k => (μ + 1) * (4 * (comparison h k 1 * weight k) +
      farFactor k 1 * weight k) := by funext k; unfold cap; ring
  rw [he]
  exact (((comparison_integrable h).const_mul _).add farFactor_integrable).const_mul _

theorem far_vanish (k μ : ℝ) :
    Tendsto (fun B => farFactor k B * (μ / B)) atTop (𝓝 0) := by
  have hi : Tendsto (fun B : ℝ => (k * B)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul k⁻¹
  have he := (((hi.const_mul 8).const_add 12).add ((hi.pow 2).const_mul 200)).mul
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul μ)
  simp only [mul_zero] at he
  simpa only [farFactor, div_eq_mul_inv, inv_pow] using he

end Transfer.Far

open Transfer.Far

/-- At each fixed thermal radius, the optical mass in horizon units
has the same limit as the mass at the moving wall. -/
def VisibleMass (e : ℕ → Exterior) (t : ℕ → ℝ) (μ : ℝ) : Prop :=
  ∀ B, 0 < B → Tendsto (fun n => (e n).Mg (B / t n)) atTop (𝓝 μ)

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A μ h B k : ℝ}

namespace Comparison

variable (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem visible_iff : VisibleMass e t μ ↔
    ∀ B, 0 < B → Tendsto (fun n =>
      (Far.mass (e n) (t n) B - Far.mass (e n) (t n) (t n * ρ n)) / t n) atTop (𝓝 0) := by
  have he (n : ℕ) (B : ℝ) :
      (Far.mass (e n) (t n) B - Far.mass (e n) (t n) (t n * ρ n)) / t n =
        (e n).Mg (B / t n) - (e n).Mg (ρ n) := by
    have ht := c.scales.positive n
    rw [Far.mass_eq _ ht, Far.mass_eq _ ht, mul_div_cancel_left₀ _ ht.ne', ← mul_sub,
      mul_div_cancel_left₀ _ ht.ne']
  simp_rw [he]
  constructor
  · intro hm B hb
    simpa only [sub_self] using (hm B hb).sub c.model.limit
  · intro hm B hb
    simpa only [sub_add_cancel, zero_add] using (hm B hb).add c.model.limit

theorem wall_deficit (hk : 0 < k) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (n : ℕ) (ha : t n * ρ n ≤ B)
    (hf : ∀ r ∈ Icc (t n * ρ n) B, h ≤ thermal (e n) (t n) r) :
    (Ns n k - N n k) / t n ≤
      4 * comparison h k B * ((e n).Mg (B / t n) - (e n).Mg (ρ n)) +
        farFactor k B * ((e n).Mg (B / t n) / B) := by
  obtain ⟨P, _, w, ho, _, hw, _, hn⟩ := c.waves.data n k hk
  obtain ⟨sol⟩ := c.model.solutions n k hk
  have ht := c.scales.positive n
  have he : t n * (e n).Mg (ρ n) = Far.mass (e n) (t n) (t n * ρ n) := by
    rw [Far.mass_eq _ ht, mul_div_cancel_left₀ _ ht.ne']
  have h₁ := Far.wall_deficit hw ho sol.reflecting sol.outgoing ht hk (c.scales.inside n)
    ha he (c.model.gap n) hh hh' hf
  rw [Far.mass_eq _ ht, sol.density, ← hn] at h₁
  rw [div_le_iff₀ ht]
  exact h₁.trans_eq (by ring)

theorem exterior_pointwise (hm : VisibleMass e t μ) (hk : 0 < k) :
    Lower (fun n => (N n k - Ns n k) / t n) 0 := by
  obtain ⟨d₀, hd₀, hf⟩ := c.scales.floor
  have hh := lt_min hd₀ (by norm_num : (0:ℝ) < 1 / 2)
  have he := thermal_floor_extend (fun n => c.scales.positive n) (fun n => c.scales.inside n)
    zero_lt_one c.scales.flat hf
  intro y hy
  obtain ⟨b, hb, hy'⟩ := ((eventually_gt_atTop 0).and
    ((far_vanish k μ).eventually_lt_const (neg_pos.mpr hy))).exists
  have hl := (((hm b hb).sub c.model.limit).const_mul
    (4 * comparison (min d₀ (1/2)) k b)).add
      (((hm b hb).div_const b).const_mul (farFactor k b))
  rw [sub_self, mul_zero, zero_add] at hl
  filter_upwards [he b hb, c.model.radius.eventually_lt_const hb, hl.eventually_lt_const hy']
    with n hn ha h'
  have h₁ := c.wall_deficit hk hh (min_le_right _ _) n ha.le hn
  rw [← neg_sub (Ns n k), neg_div]
  linarith

theorem exterior_domination (hm : VisibleMass e t μ)
    (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (hf : ∀ᶠ n in atTop, ∀ r ∈ Icc (t n * ρ n) 1, h ≤ thermal (e n) (t n) r) :
    ∀ᶠ n in atTop, ∀ᵐ k ∂volume.restrict (Ioi (0 : ℝ)),
      ‖max (-increment (t n) (N n) (Ns n) k) 0‖ ≤ cap h μ k := by
  filter_upwards [hf, c.model.radius.eventually_lt_const zero_lt_one,
    (hm 1 zero_lt_one).eventually_lt_const (show μ < μ + 1 by linarith)] with n hn ha hb
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk₀ : 0 < k := hk
  have ht := c.scales.positive n
  have hp := comparison_nonneg hk zero_lt_one hh
  have hp' := farFactor_nonneg hk zero_lt_one
  have hw := weight_pos hk₀
  have hμ : 0 < μ + 1 := by linarith [c.mass_positive]
  have he := c.wall_deficit hk hh hh' n ha.le hn
  have hu : (Ns n k - N n k) / t n ≤
      (4 * comparison h k 1 + farFactor k 1) * (μ + 1) := by
    refine he.trans ?_
    rw [add_mul, div_one]
    exact add_le_add (mul_le_mul_of_nonneg_left (by linarith [c.model.mass n]) (by positivity))
      (mul_le_mul_of_nonneg_left hb.le hp')
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  rw [increment, ← neg_mul, ← neg_div, neg_sub, cap]
  exact max_le (mul_le_mul_of_nonneg_right hu hw.le) (by positivity)

/-- The integrated negative part of the true-minus-model wall
increment vanishes under the visible-mass hypothesis alone. -/
theorem exterior_negligible (hm : VisibleMass e t μ) : Negligible t N Ns := by
  obtain ⟨d₀, hd₀, hf⟩ := c.scales.floor
  have hh := lt_min hd₀ (by norm_num : (0:ℝ) < 1 / 2)
  have he := thermal_floor_extend (fun n => c.scales.positive n) (fun n => c.scales.inside n)
    zero_lt_one c.scales.flat hf 1 zero_lt_one
  have hi (n : ℕ) : IntegrableOn (fun k => max (-increment (t n) (N n) (Ns n) k) 0)
      (Ioi 0) := (increment_integrable (c.waves.wall n) (c.model.integrable n) _).neg.sup
        (integrable_zero _ _ _)
  have hp : ∀ᵐ k ∂volume.restrict (Ioi (0:ℝ)), Tendsto (fun n =>
      max (-increment (t n) (N n) (Ns n) k) 0) atTop (𝓝 0) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hl := (c.exterior_pointwise hm hk).mul_nonneg (weight_pos hk).le
    rw [zero_mul] at hl
    apply tendsto_order.mpr
    constructor
    · intro y hy
      exact Eventually.of_forall fun _ => hy.trans_le (le_max_right _ _)
    · intro y hy
      filter_upwards [hl (-y) (neg_neg_of_pos hy)] with n hn
      exact max_lt (neg_lt.mp hn) hy
  have hv := tendsto_integral_filter_of_dominated_convergence (cap (min d₀ (1/2)) μ)
    (Eventually.of_forall fun n => (hi n).aestronglyMeasurable)
    (c.exterior_domination hm hh (min_le_right _ _) he) (cap_integrable _ _) hp
  rw [integral_zero] at hv
  exact hv

end Comparison

end HawkingRadiation
