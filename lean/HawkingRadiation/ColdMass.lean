import HawkingRadiation.ColdPhysical

/-! # Visible mass at fixed and moving radii

At equality the signed support supplies a lower bound at a fixed
outer radius. The strict slab argument gives the matching upper
bound at a thermal radius. All intermediate radii are squeezed
between these estimates.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation
open Support HawkingRadiation.Uniform

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {ρ : ℝ}

theorem CoreLimit.fixed_mass_lower (c : CoreLimit e t) (hρ : 60 ≤ ρ) :
    Lower (fun n => (e n).Mg ρ) muStar := by
  let C := cost seriesMoment muStar AStar
  let H := 12*π-2*seriesMoment
  have ht := cold_scale c.cold c.scale
  have hu := (tendsto_nhdsWithin_iff.mp ht).1
  have hr : Tendsto (fun n => atCut (reference (e n).τ) ρ) atTop (𝓝 C) := by
    have hh := ((((reference_shift (show 6 ≤ ρ by linarith)).comp ht).mul hu).sub
      ((hu.div_const (2*AStar)).const_mul penalty)).add_const C
    rw [zero_mul,zero_div,mul_zero,sub_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards with n
    rw [Function.comp_apply,div_mul_cancel₀ _ (e n).temperature.1.ne']
    unfold C
    ring
  have hs := ((hr.sub c.cold).sub
    ((tendsto_const_nhds (x := H)).div c.fixed AStar_pos.ne')).div_const seriesMoment
  have hc : (C-0-H/AStar)/seriesMoment = muStar := by
    unfold C H cost
    rw [sub_zero,add_sub_cancel_right,mul_div_cancel_left₀ _ moment_pos.ne']
  rw [hc] at hs
  apply (Lower.of_tendsto hs).mono
  filter_upwards [c.support hρ (-1) (by norm_num)] with n hn
  rw [lt_div_iff₀ (scale_pos c.scale n)] at hn
  have he : 0 ≤ excessPos (e n) ρ := le_max_right _ _
  have hx := mul_nonneg penalty_pos.le
    (add_nonneg he (div_nonneg (sq_nonneg (alpha (e n)-AStar)) (by norm_num : (0:ℝ) ≤ 8)))
  simp only [Pi.div_apply]
  rw [div_le_iff₀ moment_pos]
  unfold H
  rw [atCut, cost] at hn
  linarith only [hn,hx]

theorem Cold.intermediate_mass (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar))
    {R : ℕ → ℝ} {B : ℝ} (hB : 0 < B)
    (hr : ∀ᶠ n in atTop, 60 ≤ R n ∧ horizonScale (e n)*R n ≤ B) :
    Tendsto (fun n => (e n).Mg (R n)) atTop (𝓝 muStar) := by
  obtain ⟨c,m,_⟩ := h.rigidity he
  have hl : Lower (fun n => (e n).Mg (R n)) muStar := by
    apply (c.fixed_mass_lower (ρ := 60) le_rfl).mono
    filter_upwards [hr] with n hn
    exact (e n).optical_mass_mono (by norm_num) (show 1 ≤ R n by linarith [hn.1]) hn.1
  apply hl.squeeze (m _ hB)
  filter_upwards [hr] with n hn
  have hu : R n ≤ B / horizonScale (e n) :=
    (le_div_iff₀ (horizonScale_pos _)).mpr (by rw [mul_comm]; exact hn.2)
  have hp : 1 ≤ R n := by linarith [hn.1]
  exact (e n).optical_mass_mono hp (hp.trans hu) hu

theorem Cold.fixed_mass (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) (hρ : 60 ≤ ρ) :
    Tendsto (fun n => (e n).Mg ρ) atTop (𝓝 muStar) := by
  apply h.intermediate_mass he (R := fun _ => ρ) zero_lt_one
  have hu := h.scaled.mul_const ρ
  rw [zero_mul] at hu
  exact (hu.eventually_lt_const zero_lt_one).mono fun _ hh => ⟨hρ,hh.le⟩

end HawkingRadiation
