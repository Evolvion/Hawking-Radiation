import HawkingRadiation.NegligiblePoint

/-!
# Integrated loss in replacing the horizon by a reflecting wall

Only one spectral resolvent estimate at z = a/B² is needed. The
frequency splits and all majorants are obtained from the wave equations.
The speed floor, the diagonal estimate and the large cut may all be
eventual conditions along the sequence.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer

open Negligible

/-- Resolvent diagonal input at one frequency scale. The positive-frequency
field φ is the true reflecting solution evaluated at B. -/
def DiagonalBound (g : ℝ → ℝ) (t a B : ℝ) (N : ℝ → ℝ) : Prop :=
  ∃ φ : ℝ → ℝ,
    (∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u B = φ k) ∧
    IntegrableOn (fun k => diagonal (a / B ^ 2) k (N k) (φ k)) (Ioi 0) ∧
    (∫ k in Ioi 0, diagonal (a / B ^ 2) k (N k) (φ k)) ≤ 2 / ((a / B ^ 2) * B ^ 2)

namespace Negligible

theorem bulk_integrable (h : ℝ) : IntegrableOn (bulk h) (Ioi 0) := by
  have hc : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  exact ((weight_moment 2).const_mul (highConstant h)).add
    (hc.integrableOn.const_mul (lowFactor h))

theorem bulk_integral (h : ℝ) :
    (∫ k in Ioi 0, bulk h k) = highConstant h * Spectrum.meanSquare + lowFactor h := by
  have hc : Integrable ((Ioc (0:ℝ) 1).indicator (fun _ => (1:ℝ))) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  unfold bulk
  rw [integral_add ((weight_moment 2).const_mul (highConstant h))
    (hc.integrableOn.const_mul (lowFactor h)), integral_const_mul, integral_const_mul,
    weight_second, integral_indicator measurableSet_Ioc,
    Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
    setIntegral_const, Real.volume_real_Ioc]
  norm_num

/-- A finite estimate in units of t, without upper power bounds.
Measurability of the increment suffices for integrability of its
negative part. -/
theorem estimate {g : ℝ → ℝ} {a B t h : ℝ} {D N : ℝ → ℝ}
    (hg : Speed g t) (ht : 0 < t) (ha : t < a) (hab : a ≤ B) (hB : 1 ≤ B)
    (hh : 0 < h) (hh' : h ≤ 1) (hf : ∀ r ∈ Icc a B, h ≤ g r)
    (hwaves : ∀ k, 0 < k →
      ∃ (P Q : Solution g k (Ioi t)) (w : Wave g k (Ioi t)),
        Outgoing P ∧ Incoming Q ∧ Reflecting w a ∧ D k = P.D Q a ∧ N k = P.N a)
    (hi : AEStronglyMeasurable (fun k => (D k - N k) / t * weight k)
      (volume.restrict (Ioi 0))) (hd : DiagonalBound g t a B N) :
    (∫ k in Ioi 0, max (-((D k - N k) / t * weight k)) 0) ≤
      a ^ 2 / t * (highConstant h * Spectrum.meanSquare + lowFactor h) +
        2 * poleFactor * (a / (t * B ^ 4)) := by
  obtain ⟨φ, hφ, hdiag, hres⟩ := hd
  let R (k : ℝ) := diagonal (a / B ^ 2) k (N k) (φ k)
  let loss (k : ℝ) := max (-((D k - N k) / t * weight k)) 0
  let cap (k : ℝ) := a ^ 2 / t * bulk h k + poleFactor * (a / B ^ 2) ^ 2 / t * R k
  have hcomp : loss ≤ᵐ[volume.restrict (Ioi 0)] cap := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    obtain ⟨P, Q, w, ho, hin, hw, hD, hN⟩ := hwaves k hk
    obtain ⟨v, hv, hfield⟩ := hφ k hk
    have hu := w.eq_of_data v (convex_Ioi t) (Ioi_subset_Ioi ht.le) ha (ha.trans_le hab)
      (hw.1.trans hv.1.symm) (hw.2.trans hv.2.symm)
    unfold loss cap R
    rw [hD, hN, ← hfield, ← hu.1]
    exact pointwise ho hin hw hg ht hk ha hab hB hh hh' hf
  have hi₀ := (bulk_integrable h).const_mul (a ^ 2 / t)
  have hi₁ := hdiag.const_mul (poleFactor * (a / B ^ 2) ^ 2 / t)
  have hcap : IntegrableOn cap (Ioi 0) := hi₀.add hi₁
  have hl : IntegrableOn loss (Ioi 0) := by
    refine Integrable.mono' hcap (hi.neg.sup (aestronglyMeasurable_const (b := (0:ℝ)))) ?_
    filter_upwards [hcomp] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ loss k from le_max_right _ _)]
    exact hk
  refine (integral_mono_ae hl hcap hcomp).trans ?_
  unfold cap R
  rw [integral_add hi₀ hi₁, integral_const_mul, integral_const_mul, bulk_integral]
  have hp := poleFactor_pos
  have ha₀ := ht.trans ha
  have hB₀ := zero_lt_one.trans_le hB
  apply add_le_add_right
  exact (mul_le_mul_of_nonneg_left hres (by positivity :
    0 ≤ poleFactor * (a / B ^ 2) ^ 2 / t)).trans_eq (by field_simp)

end Negligible

/-- Negative part of the integrated replacement cost vanishes. No limit of
the wall density or the speed is used. Even t → 0 is redundant, since
t < a and a²/t → 0. -/
theorem negligible {g : ℕ → ℝ → ℝ} {a B t : ℕ → ℝ} {h : ℝ} {D N : ℕ → ℝ → ℝ}
    (hg : ∀ n, Speed (g n) (t n)) (ht : ∀ n, 0 < t n) (ha : ∀ n, t n < a n)
    (hB : ∀ᶠ n in atTop, 1 ≤ B n) (hh : 0 < h) (hh' : h ≤ 1)
    (hf : ∀ᶠ n in atTop, ∀ r ∈ Icc (a n) (B n), h ≤ g n r)
    (hs : Tendsto (fun n => a n ^ 2 / t n) atTop (𝓝 0))
    (hr : Tendsto (fun n => a n / (t n * B n ^ 4)) atTop (𝓝 0))
    (hwaves : ∀ n k, 0 < k →
      ∃ (P Q : Solution (g n) k (Ioi (t n))) (w : Wave (g n) k (Ioi (t n))),
        Outgoing P ∧ Incoming Q ∧ Reflecting w (a n) ∧
          D n k = P.D Q (a n) ∧ N n k = P.N (a n))
    (hi : ∀ n, AEStronglyMeasurable (fun k => (D n k - N n k) / t n * weight k)
      (volume.restrict (Ioi 0)))
    (hd : ∀ᶠ n in atTop, DiagonalBound (g n) (t n) (a n) (B n) (N n)) :
    Tendsto (fun n => ∫ k in Ioi 0, max (-((D n k - N n k) / t n * weight k)) 0)
      atTop (𝓝 0) := by
  have ha₀ (n : ℕ) := (ht n).trans (ha n)
  have hz : Tendsto a atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze hs (fun n => (ha₀ n).le) ?_
    intro n
    exact (le_div_iff₀ (ht n)).mpr (by nlinarith [ha n, ht n])
  have he := (hs.mul_const (highConstant h * Spectrum.meanSquare + lowFactor h)).add
    (hr.const_mul (2 * poleFactor))
  rw [zero_mul, mul_zero, add_zero] at he
  refine tendsto_const_nhds.squeeze' he
    (Eventually.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _) ?_
  filter_upwards [hB, hf, hd, hz.eventually_lt_const zero_lt_one] with n hb hfloor hdiag haz
  exact estimate (hg n) (ht n) (ha n) (haz.le.trans hb) hb hh hh' hfloor
    (hwaves n) (hi n) hdiag

end HawkingRadiation.Transfer
