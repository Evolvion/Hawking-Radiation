import HawkingRadiation.AdjointOrbit
import HawkingRadiation.RetainedLoss

/-! # A deterministic lower bound on field loss

A short outer flight to the matching radius contributes a phase error at
most k times its optical length. On the remaining orbit the energy law
for the backward row supplies the full positive cosine-deficit kernel.
This proof uses no stochastic representation of wave propagation.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

variable {e : Exterior} {k a t d s u ρ z : ℝ} {R Y : ℝ → ℝ}

theorem Exterior.Inward.speed_continuous (h : e.Inward t d s R) :
    ContinuousOn (fun u => e.g (R u)) (Icc 0 s) := by
  intro u hu
  exact (e.dg (h.region u hu).1).continuousAt.comp_continuousWithinAt (h.cont u hu)

theorem Exterior.Inward.retained_continuous (h : e.Inward t d s R) (ε k : ℝ) :
    ContinuousOn (Throat.retained e t R ε k) (Icc 0 s) := by
  have hc := h.speed_continuous
  unfold Throat.retained
  fun_prop

theorem Exterior.Inward.retained_nonneg (h : e.Inward t d s R) (ε k : ℝ) (hu : u ∈ Icc 0 s) :
    0 ≤ Throat.retained e t R ε k u :=
  mul_nonneg (le_max_right _ _) (div_nonneg (e.g_nonneg (h.region u hu).1.le) (sq_nonneg _))

namespace Transfer

def error (k z d : ℝ) := 4 * √(2 * (k*z + 2*(d-1)))

namespace Backward

variable {A B : ℝ → ℝ} {L : ℝ} (h : Backward e t k d s L R A B)

include h

theorem differential (hδ : 1 - k*z ≤ A 0) (hu : u ∈ Icc 0 s) :
    Throat.retained e t R (error k z d) k u * (2/d^3) ≤
      4 * drag e t (R u) * B u ^ 2 / t := by
  obtain ⟨hl,hu'⟩ := h.orbit.region u hu
  have ht := h.orbit.positive
  have hp := (e.speed_bounds hl).1
  have hd := hl.trans_le hu'
  have hd₀ := zero_lt_one.trans hd
  have hr₀ := zero_lt_one.trans hl
  have he : R u ≤ d^3 := hu'.trans (by
    linarith [mul_nonneg (sub_nonneg.mpr hd.le) (show 0 ≤ d^2 + d by positivity)])
  have h₀ := h.loss_point hδ hu
  rw [Throat.retained, error, drag]
  refine (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ e.g (R u) / t^2))
    (by positivity : 0 ≤ 2/d^3)).trans ?_
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (sq_nonneg (B u))]

theorem finite_loss (hδ : 1 - k*z ≤ A 0) (hs : 0 ≤ s) :
    (∫ u in (0:ℝ)..s, Throat.retained e t R (error k z d) k u) * (2/d^3) ≤ (1-L)/t := by
  let G (u : ℝ) := 4 * drag e t (R u) * B u ^ 2 / t
  have hc : ContinuousOn G (Icc 0 s) := by
    have hr := h.orbit.cont
    have hg := h.orbit.speed_continuous
    have hb := h.cb
    have hn (u : ℝ) (hu : u ∈ Icc 0 s) : t*R u ≠ 0 :=
      (mul_pos h.orbit.positive (zero_lt_one.trans (h.orbit.region u hu).1)).ne'
    unfold G drag
    fun_prop (disch := solve_by_elim)
  have he : (∫ u in (0:ℝ)..s, G u) =
      -(A s ^ 2 + B s ^ 2) / t - -(A 0 ^ 2 + B 0 ^ 2) / t := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun u => -(A u ^ 2 + B u ^ 2) / t) hs
      (((h.ca.pow 2).add (h.cb.pow 2)).neg.div_const t) _ (hc.intervalIntegrable_of_Icc hs)
    intro u hu
    apply ((h.denergy hu).neg.div_const t).congr_deriv
    unfold G
    ring
  rw [← intervalIntegral.integral_mul_const]
  refine (intervalIntegral.integral_mono_on hs
    (((h.orbit.retained_continuous _ _).mul continuousOn_const).intervalIntegrable_of_Icc hs)
    (hc.intervalIntegrable_of_Icc hs) (fun _ hu => h.differential hδ hu)).trans ?_
  rw [he, ← sub_div]
  exact div_le_div_of_nonneg_right (by
    linarith [(h.bounds 0 (left_mem_Icc.mpr hs)).2, (h.bounds s (right_mem_Icc.mpr hs)).1])
    h.orbit.positive.le

end Backward


namespace Incoming

variable {Q : Solution (thermal e t) k (Ioi t)}

theorem start_close (hi : Incoming Q) (hk : 0 < k) (hz : 0 ≤ z)
    (hy : e.Inward t ρ z Y) (he : Y z = d) :
    1 - k*z ≤ Q.rowA (t*ρ) (t*d) := by
  have ht := hy.positive
  have hρ := (hy.region 0 (left_mem_Icc.mpr hz)).1
  rw [hy.start] at hρ
  have ha := lt_mul_of_one_lt_right ht hρ
  have h := (hi.backward hy ha le_rfl).approach hk hz
  rw [Solution.backA, hy.start, (hi.row_at_wall ht ha).1, Solution.backA, he] at h
  exact h

theorem retained_loss (hi : Incoming Q) (hk : 0 < k) (hz : 0 ≤ z)
    (hy : e.Inward t ρ z Y) (he : Y z = d)
    (hr : ∀ s, 0 ≤ s → e.Inward t d s R) :
    IntegrableOn (Throat.retained e t R (error k z d) k) (Ioi 0) ∧
    (∫ u in Ioi 0, Throat.retained e t R (error k z d) k u) * (2/d^3) ≤
      (1-Complex.normSq (Q.field (t*ρ)))/t := by
  have ht := hy.positive
  have hd := hy.region z (right_mem_Icc.mpr hz)
  rw [he] at hd
  have hd₀ := zero_lt_one.trans hd.1
  have hp : 0 < 2/d^3 := by positivity
  have ha := lt_mul_of_one_lt_right ht (hd.1.trans_le hd.2)
  let F := Throat.retained e t R (error k z d) k
  let c := (1-Complex.normSq (Q.field (t*ρ)))/t
  have hb (s : ℝ) (hs : 0 ≤ s) : (∫ u in (0:ℝ)..s, F u) ≤ c/(2/d^3) := by
    refine (le_div_iff₀ hp).mpr ((hi.backward (hr s hs) ha
      (mul_le_mul_of_nonneg_left hd.2 ht.le)).finite_loss ?_ hs)
    rw [Solution.backA, (hr s hs).start]
    exact hi.start_close hk hz hy he
  have hiF : IntegrableOn F (Ioi 0) := by
    apply integrableOn_Ioi_of_intervalIntegral_norm_bounded (c/(2/d^3)) 0
      (b := id) _ tendsto_id
    · filter_upwards [eventually_ge_atTop (0:ℝ)] with s hs
      refine le_trans (le_of_eq (intervalIntegral.integral_congr ?_)) (hb s hs)
      rw [id_eq, uIcc_of_le hs]
      intro u hu
      exact Real.norm_of_nonneg ((hr s hs).retained_nonneg _ _ hu)
    · intro s
      rcases le_total 0 s with hs | hs
      · exact ((hr s hs).retained_continuous _ _).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · simp [Ioc_eq_empty_of_le hs]
  refine ⟨hiF, (le_div_iff₀ hp).mp ?_⟩
  exact le_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 hiF tendsto_id)
    ((eventually_ge_atTop (0:ℝ)).mono hb)

end Incoming
end Transfer
end HawkingRadiation
