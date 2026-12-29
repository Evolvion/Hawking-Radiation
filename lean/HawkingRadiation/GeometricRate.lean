import HawkingRadiation.DensityReturn
import HawkingRadiation.PhysicalInfimum

/-! # The finite-temperature stability rate

An error of order t² log(1/t) in the two-cost comparison is
sufficient to suppress the logarithm in the inner density estimate.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Density

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ} {P : Exterior → ℝ}

theorem CoreLimit.log_large (c : CoreLimit e t) :
    Tendsto (fun n => scaleLog (t n)) atTop atTop := by
  have ht : Tendsto t atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨c.cold,Eventually.of_forall (scale_pos c.scale)⟩
  have hu := tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp ht)
  simp only [scaleLog,one_div,log_inv]
  exact tendsto_atTop_add_const_left _ _ hu

theorem CoreLimit.log_small (c : CoreLimit e t) (k : ℕ) :
    Tendsto (fun n => t n*scaleLog (t n)^k) atTop (𝓝 0) := by
  have hu := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp c.log_large).mul_const (exp 1)
  rw [zero_mul] at hu
  apply hu.congr'
  filter_upwards with n
  rw [Function.comp_apply,mul_assoc,← exp_add]
  have he : -scaleLog (t n) + 1 = log (t n) := by unfold scaleLog; rw [one_div,log_inv]; ring
  rw [he,exp_log (scale_pos c.scale n),mul_comm]

theorem CoreLimit.log_one (c : CoreLimit e t) : ∀ᶠ n in atTop, 1 ≤ scaleLog (t n) :=
  c.log_large.eventually (eventually_ge_atTop _)

/-- The coarse estimate is only needed before comparing the two
inner integrals. -/
def Coarse (e : ℕ → Exterior) (t : ℕ → ℝ) (P : Exterior → ℝ) (ρ : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n in atTop,
    t n*(atCut (e n) ρ - atCut (reference (e n).τ) ρ) ≤
      P (e n) - P (reference (e n).τ) + K*(t n)^2 * scaleLog (t n)

theorem CoreLimit.coarse_bound (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hc : Competitor P e) (hw : Coarse e t P ρ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, excessPos (e n) ρ + (alpha (e n)-AStar)^2/8 ≤
      B*t n*scaleLog (t n) := by
  obtain ⟨K,hK,hh⟩ := hw
  have hp := penalty_pos
  refine ⟨(K+1)/penalty,by positivity,?_⟩
  filter_upwards [hh,c.log_one,c.support hρ (-1) (by norm_num)] with n hn hl hs
  have ht := scale_pos c.scale n
  rw [lt_div_iff₀ ht] at hs
  have h₁ : atCut (e n) ρ - atCut (reference (e n).τ) ρ ≤ K*t n *scaleLog (t n) := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hn,hc.cheaper n]
  field_simp
  linarith only [hs,h₁,mul_le_mul_of_nonneg_left hl ht.le]


theorem CoreLimit.log_lapse (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hc : Competitor P e) (hw : Coarse e t P ρ) :
    Tendsto (fun n => (alpha (e n)-AStar)*scaleLog (t n)) atTop (𝓝 0) := by
  obtain ⟨B,hB,hb⟩ := c.coarse_bound hρ hc hw
  have hu := (c.log_small 3).const_mul (8*B)
  rw [mul_zero] at hu
  have hi : Tendsto (fun n => ((alpha (e n)-AStar)*scaleLog (t n))^2) atTop (𝓝 0) := by
    refine tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [hb] with n hn
    have hh : (alpha (e n)-AStar)^2 ≤ 8*(B*t n*scaleLog (t n)) := by
      linarith only [hn,show 0 ≤ excessPos (e n) ρ from le_max_right _ _]
    linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (scaleLog (t n)))]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  simpa only [Function.comp_def,sqrt_sq_eq_abs,sqrt_zero] using hi.sqrt

theorem CoreLimit.log_reference (c : CoreLimit e t) :
    Tendsto (fun n => (alpha (reference (e n).τ)-AStar)*scaleLog (t n)) atTop (𝓝 0) := by
  obtain ⟨K,_,hk⟩ := reference_rates (ρ := 6) le_rfl
  have hl := c.log_small 1
  simp only [pow_one] at hl
  have hh := (c.cold.mul hl).const_mul (K*(4*π)^2)
  rw [zero_mul,mul_zero] at hh
  refine (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _) ?_)
  filter_upwards [(cold_scale c.cold c.scale).eventually hk,c.log_one] with n hn hp
  have hu := zero_le_one.trans hp
  rw [Function.comp_apply,abs_mul,abs_of_nonneg hu]
  apply (mul_le_mul_of_nonneg_right hn.1 hu).trans
  rw [c.scale]
  exact le_of_eq (by ring)

theorem CoreLimit.ratio_rate (c : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hc : Competitor P e) (hw : Coarse e t P ρ) :
    Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0) := by
  have hu := ((c.log_reference.sub (c.log_lapse hρ hc hw)).div c.fixed AStar_pos.ne').abs
  rw [sub_self,zero_div,abs_zero] at hu
  apply hu.congr'
  filter_upwards [c.log_one] with n hn
  have he := alpha_pos (e n)
  simp only [Pi.div_apply]
  conv_rhs => rhs; rw [← abs_of_nonneg (zero_le_one.trans hn)]
  rw [← abs_mul]
  congr 1
  unfold ratio
  field_simp
  ring

end HawkingRadiation
