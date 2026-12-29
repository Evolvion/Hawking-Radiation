import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integral convergence for signed spectral corrections

The unscaled physical densities are nonnegative, but their rescaled
differences from the reference spectrum may have either sign.
-/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace HawkingRadiation.Spectrum

/-- A signed version of Scheffé's lemma. The limiting correction is nonnegative,
the integrals converge, and the negative parts have vanishing integrals. -/
theorem signed_scheffe {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℝ} {F : ℕ → α → ℝ} (hf : Integrable f m)
    (hF : ∀ n, Integrable (F n) m) (hf₀ : 0 ≤ᵐ[m] f)
    (hpt : ∀ᵐ x ∂m, Tendsto (fun n => F n x) atTop (𝓝 (f x)))
    (hint : Tendsto (fun n => ∫ x, F n x ∂m) atTop (𝓝 (∫ x, f x ∂m)))
    (hneg : Tendsto (fun n => ∫ x, max (-(F n x)) 0 ∂m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |F n x - f x| ∂m) atTop (𝓝 0) := by
  let G (n : ℕ) (x : α) := |F n x - f x| - |F n x|
  have hg (n : ℕ) : Integrable (G n) m := ((hF n).sub hf).abs.sub (hF n).abs
  have ht : Tendsto (fun n => ∫ x, G n x ∂m) atTop (𝓝 (∫ x, -f x ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => |f x|)
      (fun n => (hg n).aestronglyMeasurable) hf.abs ?_ ?_
    · intro n
      filter_upwards with x
      rw [Real.norm_eq_abs]
      exact (abs_abs_sub_abs_le_abs_sub (F n x - f x) (F n x)).trans_eq (by ring_nf; simp)
    · filter_upwards [hpt, hf₀] with x hx hx₀
      have h := (hx.sub_const (f x)).abs.sub hx.abs
      simpa only [sub_self, abs_zero, zero_sub, abs_of_nonneg (show 0 ≤ f x from hx₀)] using h
  have ha : Tendsto (fun n => ∫ x, |F n x| ∂m) atTop (𝓝 (∫ x, f x ∂m)) := by
    have hc := hint.add (hneg.const_mul 2)
    rw [mul_zero, add_zero] at hc
    apply hc.congr'
    filter_upwards with n
    have hi : Integrable (fun x => max (-(F n x)) 0) m :=
      (hF n).neg.sup (integrable_zero _ _ _)
    rw [← integral_const_mul, ← integral_add (hF n) (hi.const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    rcases le_total 0 (F n x) with h | h
    · rw [max_eq_right (neg_nonpos.mpr h), abs_of_nonneg h]
      ring
    · rw [max_eq_left (neg_nonneg.mpr h), abs_of_nonpos h]
      ring
  have hc := ht.add ha
  rw [integral_neg, neg_add_cancel] at hc
  apply hc.congr'
  filter_upwards with n
  unfold G
  have hi : Integrable (fun x => |F n x - f x|) m := ((hF n).sub hf).abs
  rw [integral_sub hi (hF n).abs, sub_add_cancel]

/-- Passing from the spherical mode to the full spectrum only needs
ordering and the same limiting total correction. -/
theorem l1_of_ordered {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f : α → ℝ} {F G : ℕ → α → ℝ} (hf : Integrable f m)
    (hF : ∀ n, Integrable (F n) m) (hG : ∀ n, Integrable (G n) m)
    (hFG : ∀ n, F n ≤ᵐ[m] G n)
    (hL : Tendsto (fun n => ∫ x, |F n x - f x| ∂m) atTop (𝓝 0))
    (hgap : Tendsto (fun n => (∫ x, G n x ∂m) - ∫ x, F n x ∂m) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |G n x - f x| ∂m) atTop (𝓝 0) := by
  have he := hgap.add hL
  rw [zero_add] at he
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds he (fun n => integral_nonneg (fun _ => abs_nonneg _)) ?_
  intro n
  dsimp only
  have hi : Integrable (fun x => |F n x - f x|) m := ((hF n).sub hf).abs
  have hd : Integrable (fun x => G n x - F n x) m := (hG n).sub (hF n)
  rw [← integral_sub (hG n) (hF n), ← integral_add hd hi]
  apply integral_mono_ae ((hG n).sub hf).abs (((hG n).sub (hF n)).add ((hF n).sub hf).abs)
  filter_upwards [hFG n] with x hx
  simpa only [abs_of_nonneg (sub_nonneg.mpr hx)] using! abs_sub_le (G n x) (F n x) (f x)

end HawkingRadiation.Spectrum
