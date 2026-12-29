import HawkingRadiation.TransitionPower
import HawkingRadiation.TransitionControl
import HawkingRadiation.TransitionLaw

/-! # Two continuous response kernels at the charged exterior -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

variable {a b τ r s : ℝ} {e : Exterior}

/-- The two controls enter a common linearized optical density. -/
inductive Direction
  | lapse
  | stress

namespace Direction

def jump (d : Direction) (τ r s : ℝ) :=
  match d with
  | .lapse => hu r s (Layer.RN τ s)
  | .stress => hv r s

def optical (d : Direction) (τ r s : ℝ) := -d.jump τ r s / (Layer.RN τ r)^2

def integrand (d : Direction) (τ s r : ℝ) :=
  d.optical τ r s * pairing (Charged.exterior τ) (Charged.exterior τ) r

def price (d : Direction) (τ s : ℝ) := ∫ r in Ioi 1, d.integrand τ s r

variable (d : Direction)

theorem jump_measurable (τ : ℝ) : Measurable (fun z : ℝ × ℝ => d.jump τ z.2 z.1) := by
  cases d
  · simp only [jump,hu,Layer.RN]
    apply Measurable.ite (measurableSet_lt measurable_snd measurable_fst) <;> fun_prop
  · simp only [jump,hv]
    fun_prop

theorem optical_measurable (τ : ℝ) :
    Measurable (fun z : ℝ × ℝ => d.optical τ z.2 z.1) := by
  apply (d.jump_measurable τ).neg.div
  unfold Layer.RN
  fun_prop

theorem optical_bound (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Icc a b) (hr : 1 < r) :
    |d.optical τ r s| ≤ controlConstant a b τ / r := by
  have hp := rn_speed_bounds hτ (ha.trans_le hs.1)
  have he := control_dominated ha hab hτ hs hr ⟨hp.1.le,hp.2.1⟩
  have hx : |d.jump τ r s| ≤ |hu r s (Layer.RN τ s)|+|hv r s| := by
    cases d
    · exact le_add_of_nonneg_right (abs_nonneg _)
    · exact le_add_of_nonneg_left (abs_nonneg _)
  rw [optical,abs_div,abs_neg,abs_of_nonneg (sq_nonneg (Layer.RN τ r)),div_le_iff₀
    (sq_pos_of_pos (rn_speed_bounds hτ hr).1)]
  exact hx.trans (he.trans_eq (by ring))

theorem integrand_bound (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Icc a b) (hr : 1 < r) :
    ‖d.integrand τ s r‖ ≤ controlConstant a b τ * envelope (Charged.exterior τ) * decay r := by
  rw [Real.norm_eq_abs]
  exact pairing_majorant _ _ hr (controlConstant_pos ha hab hτ).le
    (d.optical_bound ha hab hτ hs hr)

theorem integrand_measurable (τ s : ℝ) :
    AEStronglyMeasurable (d.integrand τ s) (volume.restrict (Ioi 1)) := by
  have hm : Measurable (fun r => d.optical τ r s) :=
    (d.optical_measurable τ).comp (measurable_const.prodMk measurable_id)
  exact hm.aestronglyMeasurable.mul
    ((pairing_continuous _ _).aestronglyMeasurable measurableSet_Ioi)

theorem integrable (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Icc a b) : IntegrableOn (d.integrand τ s) (Ioi 1) := by
  refine Integrable.mono' ((decay_integrable zero_lt_one).const_mul
    (controlConstant a b τ * envelope (Charged.exterior τ))) (d.integrand_measurable τ s) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx using
    d.integrand_bound ha hab hτ hs hx

theorem jump_continuous (τ : ℝ) (hs : 1 < s) (hr : 1 < r) (hne : r ≠ s) :
    ContinuousAt (d.jump τ r) s := by
  have hp := (zero_lt_one.trans hs).ne'
  have ht := (zero_lt_one.trans hr).ne'
  cases d
  · change ContinuousAt (fun x => hu r x (Layer.RN τ x)) s
    unfold hu
    rcases lt_or_gt_of_ne hne with h | h
    · refine (continuousAt_const (y := -(1-1/r)^2)).congr ?_
      filter_upwards [lt_mem_nhds h] with x hx using (ite_eq_left hx).symm
    · let f (x : ℝ) := (-(x-1)^2/x - x*Layer.RN τ x +
        (1-x^2+5*x^2*Layer.RN τ x)*(1/x-1/r))/r
      have hf : ContinuousAt f s := by
        unfold f Layer.RN
        fun_prop (disch := assumption)
      apply hf.congr
      filter_upwards [gt_mem_nhds h] with x hx
      exact (ite_eq_right (not_lt.mpr (le_of_lt hx))).symm
  · change ContinuousAt (fun x => hv r x) s
    unfold hv
    fun_prop (disch := positivity)

theorem price_continuous (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ContinuousOn (d.price τ) (Icc a b) := by
  intro s hs
  unfold price
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun x => d.integrand_measurable τ x) ?_
    ((decay_integrable zero_lt_one).const_mul
      (controlConstant a b τ*envelope (Charged.exterior τ))) ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr using
      d.integrand_bound ha hab hτ hx hr
  have hm : ∀ᵐ r : ℝ ∂volume.restrict (Ioi 1), r ≠ s := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simp
  filter_upwards [hm,ae_restrict_mem measurableSet_Ioi] with r hne hr
  exact (((d.jump_continuous τ (ha.trans_le hs.1) hr hne).neg.div_const
    ((Layer.RN τ r)^2)).mul continuousAt_const).continuousWithinAt

end Direction

def lapsePrice := Direction.lapse.price
def stressPrice := Direction.stress.price

end HawkingRadiation.Response
