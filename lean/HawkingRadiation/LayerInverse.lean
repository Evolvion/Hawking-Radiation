import HawkingRadiation.LayerRegular
import Mathlib.Analysis.Calculus.Deriv.Inverse

/-! # The global radial coordinate of the smooth layer -/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ContDiff

namespace HawkingRadiation.Layer
open Support

variable {ι : Type} [Paths ι] {l : ι} {δ u : ℝ}

private theorem flat_ends {F : ℝ → ℝ} (hf : Differentiable ℝ F)
    (hd : ∀ u ∉ Icc (0:ℝ) 1, deriv F u = 0) :
    (∀ u ≤ 0, F u = F 0) ∧ (∀ u ≥ 1, F u = F 1) := by
  have he : ∀ a b : ℝ, a ≤ b → (∀ x ∈ Ioo a b, x ∉ Icc (0:ℝ) 1) → F b = F a := by
    intro a b hab h
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f := F)
      (f' := fun _ => 0) hab hf.continuous.continuousOn
      (fun x hx => by rw [← hd x (h x hx)]; exact (hf x).hasDerivAt)
      intervalIntegrable_const
    simpa only [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] using H
  exact ⟨fun x hx => (he x 0 hx (fun _ hv hi => hv.2.not_ge hi.1)).symm,
    fun x hx => he 1 x hx (fun _ hv hi => hv.1.not_ge hi.2)⟩

theorem A_ends (hl : l ∈ Paths.domain) (δ : ℝ) :
    (∀ u ≤ 0, A l δ u = A l δ 0) ∧ (∀ u ≥ 1, A l δ u = 1) := by
  have h := flat_ends (fun u => (dA hl δ u).differentiableAt)
    (fun u hu => by rw [(dA hl δ u).deriv, W_zero l δ hu, mul_zero])
  have he : A l δ 1 = 1 := by simp [A]
  rw [he] at h
  exact h

theorem B_ends (hl : l ∈ Paths.domain) (δ : ℝ) :
    (∀ u ≤ 0, B l δ u = 2-δ) ∧ (∀ u ≥ 1, B l δ u = B l δ 1) := by
  have h := flat_ends (fun u => (dB hl δ u).differentiableAt)
    (fun u hu => by rw [(dB hl δ u).deriv, T_zero l δ hu, mul_zero])
  have he : B l δ 0 = 2-δ := by simp [B]
  rw [he] at h
  exact h

theorem q_left (δ : ℝ) (hu : u ≤ 0) : q δ u = ci (charge δ) := by
  simp [q, smoothTransition.zero_of_nonpos hu]

theorem q_right (δ : ℝ) (hu : 1 ≤ u) : q δ u = 0 := by
  simp [q, smoothTransition.one_of_one_le hu]

theorem width_pos (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : 0 < width δ := by
  rw [width, charge_eq ⟨hδ.1.le, hδ.2⟩]
  exact sq_pos_of_pos hδ.1

theorem rad_surjective (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : Function.Surjective (rad l δ) := by
  have hd : 0 < 2-δ := by linarith [hδ.2]
  have hw := width_pos hδ
  have hb := B_pos l 1 (sub_pos.mp hd)
  apply (rad_smooth hl δ).continuous.surjective
  · apply tendsto_atTop.mpr
    intro r
    filter_upwards [eventually_ge_atTop (1:ℝ),
      eventually_ge_atTop (1+(r/B l δ 1-Paths.profile l 0)/width δ)] with u hu hur
    rw [rad, shape, q_right δ hu, (B_ends hl δ).2 u hu]
    apply (div_le_iff₀ hb).mp
    have h := (div_le_iff₀ hw).mp
      (show (r/B l δ 1-Paths.profile l 0)/width δ ≤ u-1 by linarith only [hur])
    linarith only [h]
  · apply tendsto_atBot.mpr
    intro r
    filter_upwards [eventually_le_atBot (0:ℝ),
      eventually_le_atBot (1+(r/(2-δ)-Paths.profile l (ci (charge δ)))/width δ)] with u hu hur
    rw [rad, shape, q_left δ hu, (B_ends hl δ).1 u hu]
    apply (le_div_iff₀ hd).mp
    have h := (le_div_iff₀ hw).mp
      (show u-1 ≤ (r/(2-δ)-Paths.profile l (ci (charge δ)))/width δ by linarith only [hur])
    linarith only [h]

def back (l : ι) (δ : ℝ) : ℝ → ℝ := Function.invFun (rad l δ)

theorem rad_back (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (r : ℝ) : rad l δ (back l δ r) = r :=
  Function.rightInverse_invFun (rad_surjective hl hδ) r

theorem back_rad (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (u : ℝ) : back l δ (rad l δ u) = u :=
  Function.leftInverse_invFun (rad_strictMono hl hδ).injective u

theorem back_smooth (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : ContDiff ℝ ∞ (back l δ) := by
  let e := (StrictMono.orderIsoOfSurjective (rad l δ) (rad_strictMono hl hδ)
    (rad_surjective hl hδ)).toHomeomorph
  have he : back l δ = e.symm := by
    funext r
    exact (rad_strictMono hl hδ).injective ((rad_back hl hδ r).trans (e.apply_symm_apply r).symm)
  rw [he]
  exact e.contDiff_symm_deriv (f' := velocity l δ) (fun u => (velocity_pos hl hδ u).ne')
    (drad hl δ) (rad_smooth hl δ)

theorem dback (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) (r : ℝ) :
    HasDerivAt (back l δ) (velocity l δ (back l δ r))⁻¹ r :=
  HasDerivAt.of_local_left_inverse (back_smooth hl hδ).continuous.continuousAt
    (drad hl δ _) (velocity_pos hl hδ _).ne' (Eventually.of_forall (rad_back hl hδ))

theorem left_boundary (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : 3 < rad l δ 0 := by
  have hx : 2 < shape l δ 0 := by
    rw [← aux_eq_shape l δ (le_refl 0)]
    exact aux_gt hl _ _
  rw [rad, (B_ends hl δ).1 0 le_rfl]
  nlinarith only [hx, hδ.2,
    mul_nonneg (sub_nonneg.mpr hx.le) (sub_nonneg.mpr hδ.2)]

theorem T_integral_nonpos (hl : l ∈ Paths.domain) (δ : ℝ) :
    (∫ v in (0:ℝ)..1, T l δ v) ≤ 0 := by
  have he : (∫ _ in (0:ℝ)..1, (0:ℝ)) = 0 := by simp
  apply le_trans _ he.le
  apply intervalIntegral.integral_mono_on zero_le_one
    ((T_smooth hl δ).continuous.intervalIntegrable _ _) intervalIntegrable_const
  intro v _
  have hx := aux_gt hl δ v
  have hq := (q_mem δ v).1
  have hn : 0 ≤ N (aux l δ v) (q δ v) := by
    unfold N
    exact add_nonneg (by linarith) (div_nonneg (by positivity) (by linarith))
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hn) (W_nonneg hl _ _)

theorem right_boundary (hl : l ∈ Paths.domain)
    (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) : rad l δ 1 < 6 := by
  have hT := T_integral_nonpos hl δ
  have hb : B l δ 1 ≤ 2 := (mul_le_of_le_one_right
    (show 0 ≤ 2-δ by linarith [hδ.2]) (exp_le_one_iff.mpr hT)).trans (sub_le_self _ hδ.1.le)
  have h := Paths.range hl (q_mem δ 1)
  simp only [rad, shape, sub_self, mul_zero, add_zero]
  linarith only [h.2, mul_le_mul_of_nonneg_left hb (show 0 ≤ Paths.profile l (q δ 1) by linarith [h.1])]

end HawkingRadiation.Layer
