import HawkingRadiation.WallCost
import HawkingRadiation.IncomingLimit
import HawkingRadiation.Replacement
import HawkingRadiation.LowerSigned

/-! # From spherical waves to the sharp lower slope

The inputs separate the optical matching conditions from two global
estimates on the true exterior. One is comparison of the reflecting
wall with its Schwarzschild counterpart after averaging. The other
is control of the negative part of the wall replacement. No limiting
slope, positive limiting lapse, or bound on the ADM mass is assumed.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer Support

theorem luminosity_integral (D : ℝ → ℝ) :
    luminosity D = ∫ k in Ioi 0, D k * weight k := by
  have he (k : ℝ) : D k * weight k = D k * Spectrum.p k / Spectrum.mass := by
    rw [weight, planck_mass]
    ring
  simp_rw [he]
  rw [integral_div]
  rfl

/-- Power integrability in the normalization of the paper. -/
def FinitePower (D : ℝ → ℝ) := IntegrableOn (fun k => D k * weight k) (Ioi 0)

def increment (t : ℝ) (D N : ℝ → ℝ) (k : ℝ) := (D k - N k)/t * weight k

theorem increment_integrable {D N : ℝ → ℝ} (hd : FinitePower D) (hn : FinitePower N) (t : ℝ) :
    IntegrableOn (increment t D N) (Ioi 0) := by
  have he : increment t D N = fun k => (D k * weight k - N k * weight k)/t := by
    funext k
    unfold increment
    ring
  rw [he]
  exact (Integrable.sub hd hn).div_const _

theorem increment_integral {D N : ℝ → ℝ} (hd : FinitePower D) (hn : FinitePower N) (t : ℝ) :
    (∫ k in Ioi 0, increment t D N k) = (luminosity D - luminosity N)/t := by
  have he (k : ℝ) : increment t D N k = (D k * weight k - N k * weight k)/t := by
    unfold increment
    ring
  simp_rw [he]
  rw [integral_div, integral_sub hd hn, luminosity_integral, luminosity_integral]

def Negligible (t : ℕ → ℝ) (D N : ℕ → ℝ → ℝ) : Prop :=
  Tendsto (fun n => ∫ k in Ioi 0, max (-increment (t n) (D n) (N n) k) 0) atTop (𝓝 0)

/-- D is the transmitted factor and N is the true wall density.
The comparison density will be determined by a different equation. -/
structure Waves (e : ℕ → Exterior) (t ρ : ℕ → ℝ) (D N : ℕ → ℝ → ℝ) : Prop where
  data : ∀ n k, 0 < k →
    ∃ (P Q : Solution (thermal (e n) (t n)) k (Ioi (t n)))
      (w : Wave (thermal (e n) (t n)) k (Ioi (t n))),
      Outgoing P ∧ Incoming Q ∧ Reflecting w (t n*ρ n) ∧
        D n k = P.D Q (t n*ρ n) ∧ N n k = P.N (t n*ρ n)
  sphere : ∀ n, FinitePower (D n)
  wall : ∀ n, FinitePower (N n)

/-- Geometric scale selection on a sequence. -/
structure Scales (e : ℕ → Exterior) (t d ρ : ℕ → ℝ) (R : ℕ → ℝ → ℝ) (A : ℝ) : Prop where
  cold : Tendsto t atTop (𝓝 0)
  large : Tendsto ρ atTop atTop
  small : Tendsto (fun n => (t n*ρ n)^2/t n) atTop (𝓝 0)
  orbit : Throat.Match e t d R A
  flight : Throat.Flight e t d ρ
  flat : ∀ r, 0 < r → Tendsto (fun n => thermal (e n) (t n) r) atTop (𝓝 1)
  floor : ∃ h : ℝ, 0 < h ∧ ∀ᶠ n in atTop, ∀ r ∈ Icc (t n*ρ n) 1, h ≤ thermal (e n) (t n) r

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A B μ k : ℝ}

namespace Scales

variable (s : Scales e t d ρ R A)

theorem positive (n : ℕ) (s : Scales e t d ρ R A) : 0 < t n :=
  (s.orbit.orbit n 0 le_rfl).positive

theorem inside (n : ℕ) (s : Scales e t d ρ R A) : t n < t n * ρ n :=
  lt_mul_of_one_lt_right (s.positive n) ((s.flight.inside n).1.trans_le (s.flight.inside n).2)

theorem temperature (s : Scales e t d ρ R A) :
    Tendsto (fun n => (e n).τ) atTop (𝓝 0) := by
  simp_rw [s.orbit.scale]
  simpa only [mul_zero] using s.cold.const_mul (4*π)

theorem asCold (s : Scales e t d ρ R A) (ha : 0 < A)
    (hm : Tendsto (fun n => (e n).Mg (ρ n)) atTop (𝓝 μ)) : ColdLimit e atTop A μ :=
  ⟨s.temperature, ha, ⟨d,Eventually.of_forall s.orbit.d_gt, s.orbit.radius, s.orbit.lapse⟩,
    ⟨ρ, s.large, hm⟩⟩

include s

theorem increment_floor (w : Waves e t ρ D N) (hk : 0 < k) (hB : 0 < B) (hAB : A ≤ B) :
    Lower (fun n => (D n k - N n k)/t n) (Throat.loss k/B) := by
  choose P Q U ho hi hu hd hn using fun n => w.data n k hk
  obtain ⟨h,hh,hf⟩ := s.floor
  have hp := lt_min hh (show 0 < (1:ℝ)/2 by norm_num)
  have he := thermal_floor_extend (fun n => s.positive n) (fun n => s.inside n)
    zero_lt_one s.flat hf _ (div_pos hp hk)
  simp_rw [hd, hn]
  exact thermal_replacement_lower ho hi hu hk (fun n => s.positive n)
    (fun n => s.inside n) s.cold s.small hp he s.flat
    (s.orbit.incoming_floor s.flight Q hi hk hB hAB)

theorem throat_floor (w : Waves e t ρ D N) (hn : Negligible t D N)
    (hB : 0 < B) (hAB : A ≤ B) :
    Lower (fun n => (luminosity (D n) - luminosity (N n))/t n)
      ((12*π - 2*seriesMoment)/B) := by
  have hf : IntegrableOn (fun k => Throat.loss k/B * weight k) (Ioi 0) := by
    simp_rw [div_mul_eq_mul_div]
    exact Throat.loss_weight_integrable.div_const _
  have hi := Lower.integral_signed hf
    (fun n => increment_integrable (w.sphere n) (w.wall n) (t n)) hn (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact (s.increment_floor w hk hB hAB).mul_nonneg (weight_pos hk).le)
  simp_rw [increment_integral (w.sphere _) (w.wall _), Throat.weighted_loss] at hi
  exact hi

end Scales


/-- Schwarzschild wall with the mass measured at the cut. -/
abbrev ModelWall (e : ℕ → Exterior) (t ρ : ℕ → ℝ) (Ns : ℕ → ℝ → ℝ) (μ : ℝ) :=
  Wall t (fun n => t n*ρ n) (fun n => (e n).Mg (ρ n)) Ns μ

/-- Two averaged estimates are separated from the pointwise wave problem. -/
structure Comparison (e : ℕ → Exterior) (t d ρ : ℕ → ℝ) (R D N Ns : ℕ → ℝ → ℝ)
    (A μ : ℝ) : Prop where
  scales : Scales e t d ρ R A
  waves : Waves e t ρ D N
  model : ModelWall e t ρ Ns μ
  order : ∀ᶠ n in atTop, luminosity (Ns n) ≤ luminosity (N n)
  tail : Negligible t D N

def slope (e : ℕ → Exterior) (P : ℕ → ℝ) (n : ℕ) := (P n - 1) / (e n).τ

namespace Comparison

variable (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem mass_positive : 0 < μ := by
  apply zero_lt_one.trans_le
  apply ge_of_tendsto c.model.limit
  filter_upwards [c.scales.large.eventually (eventually_ge_atTop 1)] with n hn
  exact ((e n).mass_ge_one hn).trans ((e n).M_le_Mg hn)

theorem model_cost :
    Tendsto (fun n => (luminosity (Ns n) - 1)/t n) atTop (𝓝 (seriesMoment * μ)) := by
  simp_rw [luminosity_integral]
  exact c.model.cost

theorem wall_cost : Lower (fun n => (luminosity (N n) - 1)/t n) (seriesMoment * μ) := by
  apply (Lower.of_tendsto c.model_cost).mono
  filter_upwards [c.order] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (c.scales.positive n).le

theorem two_costs (hB : 0 < B) (hAB : A ≤ B) :
    Lower (fun n => (luminosity (D n) - 1)/t n) (cost seriesMoment μ B) := by
  apply (c.wall_cost.add (c.scales.throat_floor c.waves c.tail hB hAB)).mono
  filter_upwards with n
  exact le_of_eq (by ring)

theorem slope_bound (hB : 0 < B) (hAB : A ≤ B) :
    Lower (slope e (luminosity ∘ D)) (cost seriesMoment μ B / (4*π)) := by
  rw [div_eq_mul_inv]
  apply ((c.two_costs hB hAB).mul_nonneg (by positivity : 0 ≤ (4*π)⁻¹)).mono
  filter_upwards with n
  rw [slope, Function.comp_apply, c.scales.orbit.scale]
  exact le_of_eq (by ring)


/-- Vanishing limiting lapse forces arbitrarily large first-order cost. -/
theorem divergence (hA : A ≤ 0) : Tendsto (slope e (luminosity ∘ D)) atTop atTop := by
  apply tendsto_atTop.2
  intro x
  let B := (12*π - 2*seriesMoment)/(4*π*(|x|+1))
  have hb : 0 < B := div_pos throat_pos (by positivity)
  have he : x < cost seriesMoment μ B / (4*π) := by
    rw [lt_div_iff₀ (by positivity : 0 < 4*π), cost, show
      (12*π - 2*seriesMoment)/B = 4*π*(|x|+1) by
        unfold B
        exact div_div_cancel₀ throat_pos.ne']
    linarith [mul_pos moment_pos c.mass_positive, mul_le_mul_of_nonneg_left (le_abs_self x) pi_pos.le,
      pi_pos]
  exact (c.slope_bound hb (hA.trans hb.le) x he).mono fun _ hn => hn.le

theorem first_order : Lower (slope e (luminosity ∘ D)) sigmaStar := by
  rcases le_or_gt A 0 with hA | hA
  · exact fun y _ => (c.divergence hA).eventually (eventually_gt_atTop y)
  exact (c.slope_bound hA le_rfl).weaken (c.scales.asCold hA c.model.limit).minimum

theorem larger {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n) :
    Lower (slope e P) sigmaStar := by
  apply c.first_order.mono
  filter_upwards [hp] with n hn
  exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le

theorem equality {P : ℕ → ℝ} (hp : ∀ᶠ n in atTop, luminosity (D n) ≤ P n)
    (he : Tendsto (slope e P) atTop (𝓝 sigmaStar)) : μ = muStar ∧ A = AStar := by
  have hh : slope e (luminosity ∘ D) ≤ᶠ[atTop] slope e P := by
    filter_upwards [hp] with n hn
    exact div_le_div_of_nonneg_right (sub_le_sub hn (le_refl 1)) (e n).temperature.1.le
  have ha : 0 < A := by
    by_contra! h
    obtain ⟨n,h₀,h₁,h₂⟩ := (hh.and (((c.divergence h).eventually
      (eventually_gt_atTop (sigmaStar+1))).and (he.eventually_lt_const
        (show sigmaStar < sigmaStar+1 by linarith)))).exists
    exact (not_lt.mpr h₀) (h₂.trans h₁)
  have hc := c.scales.asCold ha c.model.limit
  exact hc.equality.mp (le_antisymm (((c.slope_bound ha le_rfl).mono hh).limit_le he) hc.minimum)

end Comparison
end HawkingRadiation
