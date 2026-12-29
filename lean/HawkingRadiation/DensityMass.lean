import HawkingRadiation.Density

/-! # The common optical interval

The integral of a nonnegative density is the displacement. Monotonicity
of the weight lets us control every weighted displacement deficit
directly by the same weighted density integral.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

def tail (h : ℝ → ℝ) (s : ℝ) := ∫ u in Ioi s, h u

structure Profile (s₀ ρ : ℝ) (h : ℝ → ℝ) : Prop where
  integrable : IntegrableOn h (Ioi s₀)
  nonneg : ∀ s, s₀ < s → 0 ≤ h s
  bounded : tail h s₀ ≤ ρ

theorem weight_nonneg (s : ℝ) : 0 ≤ weight s := le_min zero_le_one (sq_nonneg _)
theorem weight_le (s : ℝ) : weight s ≤ 1 := min_le_left _ _
theorem weight_mono {s u : ℝ} (hs : 0 ≤ s) (hu : s ≤ u) : weight s ≤ weight u :=
  min_le_min le_rfl (pow_le_pow_left₀ hs hu 2)
theorem weight_cont : Continuous weight := continuous_const.min (continuous_id.pow 2)

variable {s₀ ρ χ s : ℝ} {h g : ℝ → ℝ}

theorem Profile.restrict (p : Profile s₀ ρ h) (hs : s₀ ≤ s) : IntegrableOn h (Ioi s) :=
  p.integrable.mono_set (Ioi_subset_Ioi hs)

theorem Profile.anti (p : Profile s₀ ρ h) : AntitoneOn (tail h) (Ici s₀) := by
  intro x hx y _ hxy
  apply setIntegral_mono_set (p.restrict hx) _ (Eventually.of_forall fun _ h => hxy.trans_lt h)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  exact p.nonneg u (lt_of_le_of_lt hx hu)

theorem Profile.range (p : Profile s₀ ρ h) (hs : s₀ ≤ s) : tail h s ∈ Icc 0 ρ :=
  ⟨setIntegral_nonneg measurableSet_Ioi (fun _ hu => p.nonneg _ (hs.trans_lt hu)),
    (p.anti (mem_Ici.mpr le_rfl) hs hs).trans p.bounded⟩

theorem Profile.measurable (p : Profile s₀ ρ h) :
    AEStronglyMeasurable (tail h) (volume.restrict (Ioi s₀)) := by
  have ha : Antitone (fun s => tail h (max s₀ s)) :=
    fun _ _ hxy => p.anti (mem_Ici.mpr (le_max_left _ _)) (mem_Ici.mpr (le_max_left _ _)) (max_le_max le_rfl hxy)
  apply ha.measurable.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  exact congrArg (tail h) (max_eq_right (le_of_lt hx))

def error (χ : ℝ) (h g : ℝ → ℝ) (s : ℝ) := max (χ*g s-h s) 0

theorem error_nonneg (χ : ℝ) (h g : ℝ → ℝ) (s : ℝ) : 0 ≤ error χ h g s := le_max_right _ _

theorem error_integrable (p : Profile s₀ ρ h) (q : Profile s₀ ρ g) (χ : ℝ) :
    IntegrableOn (error χ h g) (Ioi s₀) :=
  ((q.integrable.const_mul χ).sub p.integrable).sup (integrable_zero _ _ _)

theorem deficit_integrable (p : Profile s₀ ρ h) (q : Profile s₀ ρ g) (χ : ℝ) :
    IntegrableOn (fun s => weight s * error χ h g s) (Ioi s₀) := by
  have hi := error_integrable p q χ
  refine Integrable.mono' hi (weight_cont.aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
  filter_upwards with u
  have hu := error_nonneg χ h g u
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_nonneg u) hu)]
  exact mul_le_of_le_one_left hu (weight_le _)

theorem deficit_nonneg (s₀ χ : ℝ) (h g : ℝ → ℝ) : 0 ≤ deficit s₀ χ h g :=
  integral_nonneg fun u => mul_nonneg (weight_nonneg u) (error_nonneg χ h g u)

theorem tail_deficit (p : Profile s₀ ρ h) (q : Profile s₀ ρ g)
    (hp : 0 ≤ s₀) (hs : s₀ ≤ s) (χ : ℝ) :
    weight s * (χ*tail g s-tail h s) ≤ deficit s₀ χ h g := by
  have hi := ((q.restrict hs).const_mul χ).sub (p.restrict hs)
  have hj := deficit_integrable p q χ
  rw [tail, tail, ← integral_const_mul, ← integral_sub ((q.restrict hs).const_mul _) (p.restrict hs),
    ← integral_const_mul]
  refine (setIntegral_mono_on (hi.const_mul (weight s))
    (hj.mono_set (Ioi_subset_Ioi hs)) measurableSet_Ioi ?_).trans
    (setIntegral_mono_set hj (Eventually.of_forall fun u =>
      mul_nonneg (weight_nonneg u) (error_nonneg χ h g u))
      (Eventually.of_forall fun _ h => hs.trans_lt h))
  intro u hu
  exact (mul_le_mul_of_nonneg_left (le_max_left _ 0) (weight_nonneg s)).trans
    (mul_le_mul_of_nonneg_right (weight_mono (hp.trans hs) (le_of_lt hu))
      (error_nonneg χ h g u))

end HawkingRadiation.Density
