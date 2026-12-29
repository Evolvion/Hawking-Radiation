import HawkingRadiation.SharpExpansion

/-! # The smooth class with finite asymptotic mass -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open scoped ContDiff
open ReferenceWave

/-- Smoothness up to the horizon from the exterior. No condition is
placed on the extension of a field to the inside of the hole. -/
def Exterior.regularOutside (e : Exterior) :=
  ContDiffOn ℝ ∞ e.f (Ici 1) ∧ ContDiffOn ℝ ∞ e.A (Ici 1) ∧
  ContDiffOn ℝ ∞ e.E (Ici 1) ∧ ContDiffOn ℝ ∞ e.P (Ici 1) ∧
  ContDiffOn ℝ ∞ e.S (Ici 1)

def Exterior.finiteMass (e : Exterior) := ∃ μ, Tendsto e.M atTop (𝓝 μ)

def Exterior.asymptotic (e : Exterior) := e.regularOutside ∧ e.finiteMass

def Exterior.vacuumTail (e : Exterior) :=
  ∃ μ, ∀ᶠ r in atTop, e.f r = 1-μ/r ∧ e.A r = 1

theorem Layer.Smooth.outside {e : Exterior} (he : Layer.Smooth e) : e.regularOutside := by
  have hh : Ici (1:ℝ) ⊆ Ioi 0 := fun _ h => zero_lt_one.trans_le (mem_Ici.mp h)
  exact ⟨he.1.mono hh,he.2.1.mono hh,he.2.2.1.mono hh,he.2.2.2.1.mono hh,
    he.2.2.2.2.mono hh⟩

theorem Exterior.vacuumTail.finite {e : Exterior} (h : e.vacuumTail) : e.finiteMass := by
  obtain ⟨μ,hμ⟩ := h
  refine ⟨μ,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hμ,eventually_gt_atTop 0] with r hr hp
  rw [Exterior.M,hr.1,sub_sub_cancel,mul_div_cancel₀ _ hp.ne']

theorem reference_vacuum :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), (reference τ).vacuumTail := by
  filter_upwards [Angular.reference_matching] with τ hτ
  obtain ⟨_,μ,h⟩ := hτ
  exact ⟨μ,(eventually_ge_atTop 6).mono fun r hr => h.tail r hr⟩

theorem reference_asymptotic :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), (reference τ).asymptotic :=
  reference_vacuum.mono fun τ hτ => ⟨(reference_smooth τ).outside,hτ.finite⟩

def classPower (C : Exterior → Prop) (P : Exterior → ℝ) (τ : ℝ) :=
  sInf {p | ∃ e, C e ∧ e.τ = τ ∧ P e = p}

variable {C : Exterior → Prop} {P : Exterior → ℝ}

theorem class_comparison (hC : ∀ᶠ τ in 𝓝[>] (0:ℝ), C (reference τ))
    (hP : ∀ e, sphericalPower e ≤ P e) (h : Tendsto (fun τ =>
      (P (reference τ)-sphericalPower (reference τ))/τ^2) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun τ => (classPower C P τ-sphericalPower (reference τ))/τ^2)
      (𝓝[>] 0) (𝓝 0) := by
  have hb (x : ℝ) (hx : x < 0) : ∀ᶠ τ in 𝓝[>] (0:ℝ),
      sphericalPower (reference τ)+x*τ^2 ≤ classPower C P τ ∧
        classPower C P τ ≤ P (reference τ) := by
    filter_upwards [hC,reference_temperature,physical_sequential.uniform_all hx] with τ hc ht he
    let B := {p | ∃ e, C e ∧ e.τ = τ ∧ P e = p}
    have hr : P (reference τ) ∈ B := ⟨reference τ,hc,ht,rfl⟩
    have hl : ∀ y ∈ B, sphericalPower (reference τ)+x*τ^2 ≤ y := by
      rintro _ ⟨e,_,hτ,rfl⟩
      exact (he e hτ).trans (hP e)
    exact ⟨le_csInf ⟨_,hr⟩ hl,csInf_le ⟨_,fun _ => hl _⟩ hr⟩
  apply tendsto_order.mpr
  constructor
  · intro y hy
    obtain ⟨z,hz,hz'⟩ := exists_between hy
    filter_upwards [hb z hz',self_mem_nhdsWithin] with τ hh hτ
    exact hz.trans_le ((le_div_iff₀ (pow_pos (show 0 < τ from hτ) 2)).mpr
      (by linarith only [hh.1]))
  intro y hy
  filter_upwards [hb (-1) (by norm_num),h.eventually_lt_const hy] with τ hh hu
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (sub_le_sub hh.2 (le_refl _)) (sq_nonneg _)) hu

/-- Any extra falloff requirements that include the smooth reference
family for small temperatures give the same expansion. -/
theorem class_expansion (hC : ∀ᶠ τ in 𝓝[>] (0:ℝ), C (reference τ)) :
    Expansion (classPower C sphericalPower) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) ∧
    Expansion (classPower C Angular.power) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) := by
  rw [← finiteStar_eq]
  refine ⟨reference_spherical_expansion.transfer (class_comparison hC (fun _ => le_rfl) ?_),
    reference_spherical_expansion.transfer (class_comparison hC Angular.power_ge Angular.power_limit)⟩
  simp only [sub_self,zero_div]
  exact tendsto_const_nhds

theorem finite_mass_expansion :
    Expansion (classPower Exterior.asymptotic sphericalPower) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) ∧
    Expansion (classPower Exterior.asymptotic Angular.power) sigmaStar (kappaStar bStar)
      (gammaStar bStar harmonicMoment) :=
  class_expansion reference_asymptotic

end HawkingRadiation
