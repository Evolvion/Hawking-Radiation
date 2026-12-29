import HawkingRadiation.StabilityScore

/-! # The finite score deficit outside the layer

On the entire interval from six to the observation radius, the inequality
for the length forces a fixed separation from the stationary branch.
Near the observation radius the maximizing charge is zero.
-/

open Filter Real Set
noncomputable section

namespace HawkingRadiation.Stability.Outer
open Support

variable {e : Exterior} {l ρ η r : ℝ}

theorem separated (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hL : ∀ r ∈ Icc (6:ℝ) ρ, ∀ w ∈ Icc 0 (e.Z r), e.L r w ≤ 201/100) :
    e.Separated l (1/10000) 6 ρ := by
  intro r hr w hw _
  have hx : 297/100 ≤ e.x r w :=
    (le_div_iff₀ (e.L_pos (show 1 ≤ r by linarith [hr.1]) hw.1)).mpr
      (by linarith only [hr.1,hL r ⟨hr.1,hr.2.le⟩ w hw])
  have hg := X_mem hl (e.c_mem (by linarith [hr.1]) hw)
  have hu : 1/20 ≤ e.x r w - X l (e.c r w) := by linarith only [hx,hg.2]
  linarith only [pow_le_pow_left₀ (by norm_num) hu 2]

theorem lapse_loss (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hρ : 60 ≤ ρ)
    (hm : e.Mg ρ ≤ 3) (hgap : log (e.Mg ρ) - e.score l 6 (e.Z 6) ≤ η)
    (hL : ∀ r ∈ Icc (6:ℝ) ρ, ∀ w ∈ Icc 0 (e.Z r), e.L r w ≤ 201/100) :
    1-e.A 6 ≤ 10000*η := by
  have hd : 1/10000 ≤ l := by linarith [hl.1]
  have hb : ∀ v ∈ Icc 0 (e.Z ρ), e.tilted l (1/10000) ρ v ≤ log (e.Mg ρ) := by
    intro v hv
    have hr : 1 ≤ ρ := by linarith
    have hz : (0:ℝ) ∈ Icc 0 (e.Z ρ) := ⟨le_rfl,e.Z_nonneg _⟩
    have hu := (e.score_decreasing hl hρ hm).antitoneOn hz hv hv.1
    have ha := log_nonpos (e.A_pos hr).le (e.lapse_le_one hr)
    have hM := log_le_log (zero_lt_one.trans_le (e.mass_ge_one hr)) (e.M_le_Mg hr)
    have he : e.score l ρ 0 = log (e.M ρ)+l*log (e.A ρ) := by
      simp [Exterior.score,Exterior.c,Exterior.L]
    rw [he] at hu
    unfold Exterior.tilted
    linarith only [hu,hM,mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hd) ha]
  have hh := e.tilted_compare hl hd (by norm_num : (1:ℝ) < 6) (by linarith)
    (separated hl hL) (feasible e _) hb
  unfold Exterior.tilted at hh
  linarith only [hh,hgap,log_le_sub_one_of_pos (e.A_pos (by norm_num : (1:ℝ) ≤ 6))]

theorem decreasing (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hr : 40 ≤ r) (hL : ∀ w ∈ Icc 0 (e.Z r), e.L r w ≤ 201/100) :
    StrictAntiOn (e.score l r) (Icc 0 (e.Z r)) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 1 < r := by linarith
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 (e.Z r))
  · exact fun _ hw => (e.score_partial hl hr1 hw).continuousAt.continuousWithinAt
  rw [interior_Icc]
  intro w hw
  have hv : w ∈ Icc 0 (e.Z r) := Ioo_subset_Icc_self hw
  rw [(e.score_partial hl hr1 hv).deriv, Exterior.marginal]
  have hc := e.c_mem hr1.le hv
  have hL' := e.L_pos hr1.le hv.1
  have hx : 15 ≤ e.x r w :=
    (le_div_iff₀ hL').mpr (by linarith [hL w hv])
  have hk := kappa_bounds hl hc
  apply div_neg_of_neg_of_pos _ (mul_pos hr0 hL')
  nlinarith [hc.2, hk.1]

theorem mass_gap {m x : ℝ} (hm : m ≤ 3) (hm' : 0 < m) (hx : 0 < x)
    (hη : 0 ≤ η) (h : log m - log x ≤ η) : m-x ≤ 3*η := by
  have hc := log_le_sub_one_of_pos (div_pos hx hm')
  rw [log_div hx.ne' hm'.ne'] at hc
  have he : 1-η ≤ x/m := by linarith
  linarith only [(le_div_iff₀ hm').mp he,mul_le_mul_of_nonneg_right hm hη]

theorem outer_gap (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hρ : 60 ≤ ρ)
    (hm : e.Mg ρ ≤ 3) (hη : 0 ≤ η)
    (hgap : log (e.Mg ρ) - e.score l 6 (e.Z 6) ≤ η)
    (hL : ∀ r ∈ Icc (6:ℝ) ρ, ∀ w ∈ Icc 0 (e.Z r), e.L r w ≤ 201/100) :
    e.Mg ρ - e.L 6 (e.Z 6) ≤ 3*η ∧ e.M ρ - e.M (ρ-1) ≤ 3*η := by
  have hr : 1 ≤ ρ := by linarith
  have hx : 40 ≤ ρ-1 := by linarith
  have hp := zero_lt_one.trans_le ((e.mass_ge_one hr).trans (e.M_le_Mg hr))
  have hs : e.score l 6 (e.Z 6) ≤ log (e.M (ρ-1)) := by
    apply e.score_compare (b := ρ-1) hl (by norm_num) (by linarith) (feasible e _)
    intro w hw
    have hz : (0:ℝ) ∈ Icc 0 (e.Z (ρ-1)) := ⟨le_rfl,e.Z_nonneg _⟩
    have hc := (decreasing hl hx (hL _ ⟨by linarith,by linarith⟩)).antitoneOn hz hw hw.1
    exact hc.trans (by simpa [Exterior.L] using e.score_log_le hl (by linarith : 1 ≤ ρ-1) hz)
  constructor
  · exact mass_gap hm hp (e.L_pos (by norm_num) (e.Z_nonneg 6)) hη
      (by linarith only [hgap,e.score_log_le hl (by norm_num : (1:ℝ) ≤ 6) (feasible e _)])
  have hh := mass_gap hm hp (zero_lt_one.trans_le (e.mass_ge_one (by linarith : 1 ≤ ρ-1)))
    hη (by linarith only [hs,hgap])
  linarith only [hh,e.M_le_Mg hr]

end HawkingRadiation.Stability.Outer
