import HawkingRadiation.TransitionLaw
import HawkingRadiation.TransitionRadial
import HawkingRadiation.TransitionControlIntegral
import HawkingRadiation.ExteriorClass

/-! # Local minimality and a positive response on a closed annulus -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response
open Transfer HawkingRadiation.Uniform

variable {a b τ : ℝ} {e : Exterior} {U V : ℝ → ℝ}

/-- The size is the integral of the two nonnegative controls. The
comparison holds at the prescribed temperature and fixed horizon area. -/
def LocalMinimum (τ a b : ℝ) : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∀ e : Exterior, Layer.Smooth e → e.finiteMass →
    Localized e a b → e.τ = τ → size e a b < η → Charged.power τ ≤ sphericalPower e

theorem Localized.zero_power (he : Localized e a b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (ht : e.τ = τ) (hm : size e a b = 0) : sphericalPower e = Charged.power τ := by
  let t := horizonScale e
  have hp : 0 < t := horizonScale_pos e
  have hs : horizonScale (Charged.exterior τ) = t := by
    rw [horizonScale,Charged.temperature hτ]
    exact congrArg (fun u => u/(4*π)) ht.symm
  have hu : ∀ x, t < x →
      1/thermal e t x - 1/thermal (Charged.exterior τ) t x = 0 := by
    intro x hx
    have hc := he.speed_bound ht ((one_lt_div hp).mpr hx)
    rw [hm,mul_zero] at hc
    have hh := sub_eq_zero.mp (abs_nonpos_iff.mp hc)
    rw [thermal,thermal,hh,Charged.exterior_eq hτ,Exterior.g]
    change 1/Layer.RN τ (x/t) - 1/((1:ℝ)*Layer.RN τ (x/t)) = 0
    rw [one_mul,sub_self]
  have h₀ := exteriorSpectrum_physical (Charged.exterior τ)
  rw [hs] at h₀
  rw [sphericalPower,Charged.power,Charged.spectrum,luminosity_integral,luminosity_integral]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro k hk
  obtain ⟨P,Q,ho,hi,r,hr,hw⟩ := h₀ k hk
  obtain ⟨Z,Y,hz,hj,s,hs',hy⟩ := exteriorSpectrum_physical e k hk
  have hd := exact_difference (thermal_speed (Charged.exterior τ) hp) (thermal_speed e hp)
    ho hi hz hj hp hk hr hs' (le_refl (0:ℝ)) (fun x hx => by rw [hu x hx,abs_zero,zero_div])
  rw [setIntegral_eq_zero_of_forall_eq_zero (fun x hx => by rw [hu x hx,zero_mul])] at hd
  dsimp only
  rw [hw,hy,sub_eq_zero.mp hd]

theorem firstVariation_lower {m : ℝ} (ha : 1 < a) (he : Localized e a b)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hm : ∀ s ∈ Icc a b, m ≤ U s ∧ m ≤ V s) :
    m * size e a b ≤ firstVariation e a b U V := by
  have hs : Icc a b ⊆ Ici (1:ℝ) := fun _ h => ha.le.trans h.1
  have hc := he.cr.mono hs
  have hd := he.ct.mono hs
  rw [firstVariation,size,← integral_const_mul]
  refine setIntegral_mono_on ((continuousOn_const.mul (hc.add hd)).integrableOn_Icc)
    (((hU.mul hc).add (hV.mul hd)).integrableOn_Icc) measurableSet_Icc ?_
  intro s hx
  have hp := ha.trans_le hx.1
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (hm s hx).1 (radial_nonneg e hp))
    (mul_le_mul_of_nonneg_right (hm s hx).2 (tangential_nonneg e hp))

namespace VariationLaw

/-- A strictly positive pair gives a quantitative local lower bound.
This direction holds for every localized exterior, including those
outside the smooth finite-mass class. -/
theorem strict_growth (law : VariationLaw τ a b U V)
    (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hp : ∀ s ∈ Icc a b, 0 < U s ∧ 0 < V s) :
    ∃ m : ℝ, 0 < m ∧ ∃ η : ℝ, 0 < η ∧ ∀ e : Exterior, Localized e a b →
      e.τ = τ → size e a b ≤ η → Charged.power τ + m * size e a b ≤ sphericalPower e := by
  obtain ⟨x,hx,hu⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hU
  obtain ⟨y,hy,hv⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab.le) hV
  let m := min (U x) (V y)
  have hm : 0 < m := lt_min (hp x hx).1 (hp y hy).2
  obtain ⟨η,hη,hh⟩ := law (m/2) (half_pos hm)
  refine ⟨m/2,half_pos hm,η,hη,?_⟩
  intro e he ht hs
  rcases he.size_nonneg.eq_or_lt with hz|hz
  · rw [← hz, mul_zero,add_zero,he.zero_power ⟨hτ.1,hτ.2.le⟩ ht hz.symm]
  have hl := firstVariation_lower (m := m) ha he hU hV
    (fun s h => ⟨(min_le_left _ _).trans (hu h),(min_le_right _ _).trans (hv h)⟩)
  linarith only [hl,(abs_le.mp (hh e he ht hz hs)).1]

theorem sufficient (law : VariationLaw τ a b U V)
    (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hp : ∀ s ∈ Icc a b, 0 < U s ∧ 0 < V s) : LocalMinimum τ a b := by
  obtain ⟨m,hm,η,hη,hh⟩ := law.strict_growth ha hab hτ hU hV hp
  refine ⟨η,hη,?_⟩
  intro e _ _ he ht hs
  exact (le_add_of_nonneg_right (mul_nonneg hm.le he.size_nonneg)).trans (hh e he ht hs.le)

end VariationLaw
end HawkingRadiation.Response
