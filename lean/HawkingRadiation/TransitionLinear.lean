import HawkingRadiation.TransitionKernels

/-! # Integrating the two layer responses against arbitrary controls -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

namespace Direction

theorem joint (d : Direction) (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    Integrable (Function.uncurry (fun s r => d.integrand τ s r * w s))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioi 1))) := by
  let C := controlConstant a b τ * envelope (Charged.exterior τ)
  have hi := hw.integrableOn_Icc (μ := volume)
  refine Integrable.mono' (hi.integrable.norm.mul_prod ((decay_integrable zero_lt_one).const_mul C))
    ?_ ?_ <;> rw [Measure.prod_restrict]
  · have hs : MeasurableSet ((Icc a b) ×ˢ (Ioi (1:ℝ))) :=
      measurableSet_Icc.prod measurableSet_Ioi
    have hc : ContinuousOn (fun z : ℝ × ℝ => w z.1) ((Icc a b) ×ˢ (Ioi (1:ℝ))) :=
      hw.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hp : ContinuousOn (fun z : ℝ × ℝ =>
        pairing (Charged.exterior τ) (Charged.exterior τ) z.2) ((Icc a b) ×ˢ (Ioi (1:ℝ))) :=
      (pairing_continuous _ _).comp continuous_snd.continuousOn (fun _ hz => hz.2)
    exact ((d.optical_measurable τ).aestronglyMeasurable.mul (hp.aestronglyMeasurable hs)).mul
      (hc.aestronglyMeasurable hs)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioi)] with z hz
  obtain ⟨s,r⟩ := z
  rw [Function.uncurry_apply_pair,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (d.integrand_bound ha hab hτ hz.1 hz.2) (norm_nonneg _)

end Direction

def density (e : Exterior) (τ a b r : ℝ) :=
  -speedChange e (Layer.RN τ) a b r / (Layer.RN τ r)^2

def linear (e : Exterior) (τ a b r : ℝ) :=
  density e τ a b r * pairing (Charged.exterior τ) (Charged.exterior τ) r

def costs (e : Exterior) (τ s r : ℝ) :=
  Direction.lapse.integrand τ s r * radial e s +
    Direction.stress.integrand τ s r * tangential e s

namespace Localized

variable (he : Localized e a b) (hτ : τ ∈ Ioc (0:ℝ) 1)
include he hτ

theorem costs_integrable :
    Integrable (Function.uncurry (costs e τ))
      ((volume.restrict (Icc a b)).prod (volume.restrict (Ioi 1))) := by
  have hs : Icc a b ⊆ Ici (1:ℝ) := fun _ h => he.start.le.trans h.1
  exact (Direction.lapse.joint he.start he.order hτ (he.cr.mono hs)).add
    (Direction.stress.joint he.start he.order hτ (he.ct.mono hs))

theorem price_at (hs : s ∈ Icc a b) :
    (∫ r in Ioi 1, costs e τ s r) = lapsePrice τ s * radial e s + stressPrice τ s * tangential e s := by
  unfold costs
  rw [integral_add ((Direction.lapse.integrable he.start he.order hτ hs).mul_const _)
    ((Direction.stress.integrable he.start he.order hτ hs).mul_const _),
    integral_mul_const,integral_mul_const]
  rfl

end Localized

theorem linear_at (e : Exterior) (a b τ r : ℝ) :
    (∫ s in Icc a b, costs e τ s r) = linear e τ a b r := by
  unfold linear density speedChange
  rw [← integral_neg,← integral_div,← integral_mul_const]
  refine setIntegral_congr_fun measurableSet_Icc (fun s _ => ?_)
  simp only [costs,Direction.integrand,Direction.optical,Direction.jump]
  ring

theorem linear_integrable (he : Localized e a b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    IntegrableOn (linear e τ a b) (Ioi 1) := by
  refine ((he.costs_integrable hτ).integral_prod_right).congr ?_
  exact .of_forall fun r => linear_at e a b τ r

theorem linear_eq (he : Localized e a b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    firstVariation e a b (lapsePrice τ) (stressPrice τ) =
      ∫ r in Ioi 1, linear e τ a b r := by
  rw [firstVariation]
  refine Eq.trans ?_ ((integral_integral_swap (f := costs e τ)
    (he.costs_integrable hτ)).trans ?_)
  · exact setIntegral_congr_fun measurableSet_Icc (fun _ hs => (he.price_at hτ hs).symm)
  exact setIntegral_congr_fun measurableSet_Ioi (fun r _ => linear_at e a b τ r)

end HawkingRadiation.Response
