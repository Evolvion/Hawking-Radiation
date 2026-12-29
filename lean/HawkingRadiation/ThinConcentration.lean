import HawkingRadiation.ThinLayer

/-! # Concentration of the charge drop at five horizon radii -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Thin

open Layer

open Index

theorem at_radius (u : ℝ) (hu : 0 ≤ u) : Continuous (fun d => rad five d u) := by
  have hh := (continuous_aux valid).comp
    (show Continuous (fun d : ℝ => (d,u)) from continuous_id.prodMk continuous_const)
  change Continuous (fun d => aux five d u) at hh
  simp_rw [aux_eq_shape five _ hu] at hh
  exact hh.mul (continuous_B valid u)

theorem radii : Tendsto innerRadius (𝓝[>] (0:ℝ)) (𝓝 5) ∧
    Tendsto outerRadius (𝓝[>] (0:ℝ)) (𝓝 5) := by
  have h₀ : rad five 0 0 = 5 := by
    rw [rad,shape,q_left 0 le_rfl,charge_zero,ci_zero,at_zero,X_right,
      (B_ends valid 0).1 _ le_rfl]
    norm_num [width]
  have h₁ : rad five 0 1 = 5 := by
    rw [rad,shape,q_right 0 le_rfl,at_zero,X_left,outer_mass]
    simp only [sub_self,mul_zero,add_zero,div_mul_cancel₀ _ mass_pos.ne']
  have hi := (at_radius 0 le_rfl).continuousAt.tendsto.comp cold
  have ho := (at_radius 1 zero_le_one).continuousAt.tendsto.comp cold
  rw [h₀] at hi
  rw [h₁] at ho
  exact ⟨hi,ho⟩

private theorem W_eq {d : ℝ} (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    (Layer.exterior valid hd).W = fun r => r^2*Qr five d r := by
  funext r
  change r^2*(-2*(-Qr five d r/2)) = _
  ring

private theorem charge_drop {d : ℝ} (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    AntitoneOn (Layer.exterior valid hd).W (Ici 1) := by
  let e := Layer.exterior valid hd
  have hc : ContinuousOn e.W (Ici 1) :=
    (continuousOn_id.pow 2).mul (continuousOn_const.mul e.cP)
  have hh : MonotoneOn (fun r => -e.W r) (Ici 1) := by
    refine monotone_from_horizon hc.neg ?_
    intro r hr
    rw [show e.W = _ from W_eq hd]
    have h := (radial_equations valid hd hr).dW
    simp only [id_eq,one_mul] at h
    refine ⟨_,h.neg,neg_nonneg.mpr ?_⟩
    rcases lt_or_ge (back five d r) 0 with hu|hu
    · have h₀ : back five d r ∉ Icc (0:ℝ) 1 := fun h => hu.not_ge h.1
      rw [Ur,W_zero five d h₀,mul_zero,zero_div,mul_zero]
    have hx := aux_gt valid d (back five d r)
    rw [aux_eq_shape five d hu,← ratio_back valid hd,lt_div_iff₀ (Br_pos five r hd)] at hx
    have hr' : 0 < r := by linarith
    have hb : Br five d r/r < 1/2 := (div_lt_iff₀ hr').mpr (by linarith)
    have hf : 1/2 < Fr five d r := by
      change 1/2 < 1-Br five d r/r+Qr five d r
      linarith [Qr_nonneg five d r]
    have hs : 1-5*Fr five d r-Qr five d r ≤ 0 := by linarith [Qr_nonneg five d r]
    exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hr'.le hs)
      (Ur_nonneg valid hd hr'.le)
  exact fun _ hx _ hy h => neg_le_neg_iff.mp (hh hx hy h)

theorem concentration : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    3 < innerRadius τ ∧ innerRadius τ < outerRadius τ ∧ outerRadius τ < 6 ∧
    (exterior τ).S = (exterior τ).E ∧ AntitoneOn (exterior τ).W (Ici 1) ∧
    (∀ r ∈ Ico 1 (innerRadius τ), (exterior τ).W r = 1-delta τ) ∧
    (∀ r > outerRadius τ, (exterior τ).W r = 0) := by
  filter_upwards [selected] with τ h
  have hd := h.1
  rw [exterior,Function.comp_apply,family_eq valid hd]
  refine ⟨left_boundary valid hd,rad_strictMono valid hd zero_lt_one,right_boundary valid hd,
    rfl,charge_drop hd,?_,?_⟩
  · intro r hr
    have hp : 0 < r := zero_lt_one.trans_le hr.1
    simp only [W_eq hd,(core_before valid hd hp hr.2).2.2.1]
    field_simp
  · intro r hr
    simp only [W_eq hd,(vacuum_after valid hd hr).2.2.1,mul_zero]

end HawkingRadiation.Thin
