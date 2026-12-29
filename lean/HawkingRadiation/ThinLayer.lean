import HawkingRadiation.Reference
import HawkingRadiation.ThinCurve

/-! # The thin layer as a smooth path at prescribed temperature -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Thin

open Layer

/-- The limiting curve has a single radius. Positive width is supplied
by the same regularization used for the optimizing path. -/
inductive Index where
  | five

open Index

instance thinPaths : Paths Index where
  domain := univ
  profile := fun _ => X
  tangent := fun _ c => -(X c*Support.N (X c) c / Support.D (X c) c)
  range := fun _ hc => X_mem hc
  smooth := fun _ => X_smooth
  derivative := fun _ hc => dX hc
  orientation := fun _ _ => by exact (neg_add_cancel _).le

theorem valid : five ∈ Paths.domain := mem_univ _

theorem at_zero : Paths.profile five = X := rfl

theorem inner_lapse : A five 0 0 = alpha := by
  let F (u : ℝ) := -log (Y (Layer.q 0 u))
  have h : (∫ v in (1:ℝ)..0, W five 0 v) = F 0-F 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) ?_
      ((W_smooth valid 0).continuous.intervalIntegrable _ _)
    intro u _
    have hc := q_mem 0 u
    have hh := (((Y_regular hc).2.log (Y_pos hc).ne').neg).comp u (q_hasDeriv 0 u)
    refine hh.congr_deriv ?_
    rw [W,aux_zero,at_zero,D_eq hc]
    ring
  rw [A,h]
  simp only [F,q_left 0 le_rfl,charge_zero,ci_zero,q_right 0 le_rfl,Y_right,Y_left,
    log_one,neg_zero,zero_sub,neg_neg,exp_log alpha_pos]

theorem outer_mass : B five 0 1 = mass := by
  let F (u : ℝ) := -log (X (Layer.q 0 u))
  have h : (∫ v in (0:ℝ)..1, T five 0 v) = F 1-F 0 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) ?_
      ((T_smooth valid 0).continuous.intervalIntegrable _ _)
    intro u _
    have hc := q_mem 0 u
    have hh := (((dX_at hc).log (X_pos hc).ne').neg).comp u (q_hasDeriv 0 u)
    refine hh.congr_deriv ?_
    rw [T,W,aux_zero,at_zero]
    have hx := X_pos hc
    have hd := D_pos hc
    field_simp
  rw [B,h,sub_zero]
  simp only [F,q_right 0 le_rfl,q_left 0 le_rfl,charge_zero,ci_zero,X_right,X_left]
  rw [show -(log (5/mass))- -log (5/2) = -(log (5/mass)-log (5/2)) by ring,
    ← mass_integral,mass_eq]

def delta := parameter valid
def exterior := family valid ∘ delta
def outsideMass (τ : ℝ) := B five (delta τ) 1
def innerRadius (τ : ℝ) := rad five (delta τ) 0
def outerRadius (τ : ℝ) := rad five (delta τ) 1

theorem smooth (τ : ℝ) : Layer.Smooth (exterior τ) := family_smooth valid _

theorem selected : ∀ᶠ τ in 𝓝[>] (0:ℝ), delta τ ∈ Ioc (0:ℝ) (1/4) ∧ (exterior τ).τ = τ :=
  parameter_spec valid

theorem cold : Tendsto delta (𝓝[>] (0:ℝ)) (𝓝 0) :=
  (tendsto_nhdsWithin_iff.mp (parameter_tendsto valid)).1

theorem lapse_limit :
    Tendsto (fun τ => (exterior τ).A 1) (𝓝[>] (0:ℝ)) (𝓝 alpha) := by
  have hh := (continuous_A valid 0).continuousAt.tendsto.comp cold
  rw [inner_lapse] at hh
  refine hh.congr' ?_
  filter_upwards [selected] with τ h
  simp only [exterior,Function.comp_apply,family_eq valid h.1]
  exact (core_region valid h.1 zero_lt_one (by norm_num)).2.1.symm

theorem mass_limit : Tendsto outsideMass (𝓝[>] (0:ℝ)) (𝓝 mass) := by
  have hh := (continuous_B valid 1).continuousAt.tendsto.comp cold
  rw [outer_mass] at hh
  exact hh

end HawkingRadiation.Thin
