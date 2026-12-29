import HawkingRadiation.Outer
import HawkingRadiation.FlightAverage

/-! # The short-flight conclusion

The spherical power budget controls the positive wall increment. An
adjoint phase estimate then forces the optical flight from every fixed
radius to the outer cut to vanish. Neither uniform convergence in
frequency nor measurability of a choice of fundamental solutions is
needed for this step.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Outer

open Transfer

variable {e : ℕ → Exterior} {t ρ : ℕ → ℝ} {D N Ns : ℕ → ℝ → ℝ} {μ x y k K : ℝ}
    (o : Outer e t ρ D N Ns μ)

private theorem loss_algebra {L F error scale δ : ℝ}
    (hl : 0 ≤ L) (hf : 1/2 ≤ F*scale) (he : error*scale ≤ 1)
    (hd : (L*F-error)*scale ≤ δ) : L ≤ 2*(|δ|+1) := by
  linarith only [mul_le_mul_of_nonneg_left hf hl, he, hd, le_abs_self δ]

include o

theorem window_pointwise (hx : 1 < x) (hxy : x ≤ y) (hk : 0 < k) :
    ∀ᶠ n in atTop, window (e n) (t n) (ρ n) x y k * weight k ≤
      8 * (t n*ρ n^2) * (|increment (t n) (D n) (N n) k| + weight k) := by
  choose P Q U ho hi hu hd hn using fun n => o.waves.data n k hk
  let a := fun n => t n*ρ n
  have ht := o.model.scale
  have hg (n : ℕ) := thermal_speed (e n) (ht n)
  obtain ⟨h,hh,hf⟩ := o.floor
  have hh' := lt_min hh (show 0 < (1:ℝ)/2 by norm_num)
  have hc := thermal_floor_extend ht o.inside zero_lt_one o.flat hf
  have hN := density_limit ho hu hg hk o.inside o.model.radius o.flat hh' hc
  have hm := impedance_limit ho hu hg hk ht o.inside o.cold o.model.small hh'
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
  rw [sub_zero, mul_one] at hco
  have herr := ((hre.add hm).add ((o.cold.const_mul (2*k^2)).mul hN)).mul hN
  rw [mul_zero, zero_mul, add_zero, add_zero, zero_mul] at herr
  filter_upwards [o.large.eventually (eventually_ge_atTop y),
    hco.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
    herr.eventually_lt_const zero_lt_one] with n hy hf' he'
  have hl := sub_nonneg.mpr (((hi n).contracts (ht n) (o.inside n)).rows.1)
  have hb := loss_algebra (div_nonneg hl (ht n).le) hf'.le he'.le
    ((ho n).replacement (hi n) (ht n) hk (o.inside n))
  have hw := (hi n).flight_loss (ht n) hx hxy hy
  rw [window_eq _ _ _ _ hxy, increment, hd n, hn n, abs_mul, abs_of_pos (weight_pos hk)]
  have he := (div_le_iff₀ (ht n)).mp hb
  have he' := hw.trans (mul_le_mul_of_nonneg_left he (by positivity))
  linarith only [mul_le_mul_of_nonneg_right he' (weight_pos hk).le]


theorem window_limit (h : ∀ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ K)
    (hx : 1 < x) (hxy : x ≤ y) :
    Tendsto (fun n => ∫ k in Ioi 0, window (e n) (t n) (ρ n) x y k * weight k)
      atTop (𝓝 0) := by
  let W n k := window (e n) (t n) (ρ n) x y k * weight k
  let F n := increment (t n) (D n) (N n)
  let c n := 8 * (t n*ρ n^2)
  let J n k := c n * (|F n k| + weight k)
  let E n k := max (W n k - J n k) 0
  have hw (n : ℕ) : IntegrableOn (W n) (Ioi 0) :=
    window_integrable _ _ hx hxy (o.outside n)
  have hi (n : ℕ) : IntegrableOn (F n) (Ioi 0) :=
    increment_integrable (o.waves.sphere n) (o.waves.wall n) _
  have hj (n : ℕ) : IntegrableOn (J n) (Ioi 0) :=
    ((hi n).abs.add weight_integrable).const_mul _
  have he (n : ℕ) : IntegrableOn (E n) (Ioi 0) :=
    ((hw n).sub (hj n)).sup (integrable_zero _ _ _)
  have hc (n : ℕ) : 0 ≤ c n := mul_nonneg (by norm_num)
    (mul_nonneg (o.model.scale n).le (sq_nonneg _))
  have hr : Tendsto (fun n => ∫ k in Ioi 0, E n k) atTop (𝓝 (∫ _ in Ioi (0:ℝ), (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun k => (y-x)*weight k)
      (fun n => (he n).aestronglyMeasurable) (weight_integrable.const_mul _) ?_ ?_
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hp := weight_pos hk
      have h₀ : 0 ≤ J n k := mul_nonneg (hc n) (add_nonneg (abs_nonneg _) hp.le)
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ E n k from le_max_right _ _)]
      exact max_le ((sub_le_self _ h₀).trans (mul_le_mul_of_nonneg_right
        (window_bounds _ _ _ hx hxy (o.outside n)).2 hp.le))
        (mul_nonneg (sub_nonneg.mpr hxy) hp.le)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      apply tendsto_const_nhds.congr'
      filter_upwards [o.window_pointwise hx hxy hk] with n hn
      exact (max_eq_right (sub_nonpos.mpr hn)).symm
  rw [integral_zero] at hr
  obtain ⟨C,hC⟩ := o.abs_bounded h
  have ht := ((o.small.const_mul 8).mul_const (C+1)).add hr
  rw [mul_zero, zero_mul, zero_add] at ht
  refine tendsto_const_nhds.squeeze' ht ?_ ?_
  · filter_upwards with n
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    exact mul_nonneg (window_bounds _ _ _ hx hxy (o.outside n)).1 (weight_pos hk).le
  filter_upwards [hC] with n hn
  have h₁ : (∫ k in Ioi 0, J n k) ≤ c n * (C+1) := by
    unfold J
    rw [integral_const_mul, integral_add (hi n).abs weight_integrable, weight_unit]
    exact mul_le_mul_of_nonneg_left (add_le_add_left hn _) (hc n)
  refine le_trans (b := (∫ k in Ioi 0, J n k) + ∫ k in Ioi 0, E n k)
    ?_ (add_le_add h₁ le_rfl)
  rw [← integral_add (hj n) (he n)]
  refine integral_mono (hw n) ((hj n).add (he n)) ?_
  intro k
  change W n k ≤ J n k + max (W n k - J n k) 0
  linarith [le_max_left (W n k - J n k) 0]


theorem short (h : ∀ᶠ n in atTop, slope e (luminosity ∘ D) n ≤ K) (hy : 1 < y) :
    Tendsto (fun n => (e n).flight (t n) (ρ n) y) atTop (𝓝 0) := by
  obtain ⟨x,hx,hxy⟩ := exists_between hy
  have hc : 0 < bandWeight*((y-x)/36) := mul_pos bandWeight_pos
    (div_pos (sub_pos.mpr hxy) (by norm_num))
  have hl := (o.window_limit h hx hxy.le).div_const (bandWeight*((y-x)/36))
  rw [zero_div] at hl
  have hm : Tendsto (fun n => min 1 ((e n).flight (t n) (ρ n) y ^ 2)) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hl
      (Eventually.of_forall fun _ => le_min zero_le_one (sq_nonneg _)) ?_
    filter_upwards [o.large.eventually (eventually_ge_atTop y)] with n hn
    rw [le_div_iff₀ hc, mul_comm]
    exact window_lower (o.model.scale n) hx hxy.le hn
  have hh := hm.sqrt
  rw [Real.sqrt_zero] at hh
  apply hh.congr'
  filter_upwards [hm.eventually_lt_const zero_lt_one,
    o.large.eventually (eventually_ge_atTop y)] with n he hn
  have he' := (min_lt_iff.mp he).resolve_left (lt_irrefl _)
  rw [min_eq_right he'.le, sqrt_sq ((e n).flight_nonneg (o.model.scale n) hy hn)]

end HawkingRadiation.Outer
