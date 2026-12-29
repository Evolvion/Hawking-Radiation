import HawkingRadiation.ReferenceWaveFreeze

/-! # Dominated convergence at the two ends of a logarithmic region

The finite remainder has two independent scales. Clip its density at
M t and integrate the discarded part in the stretched variable r/t.
Each part then admits a single integrable majorant. No intermediate
dividing radius needs to be selected.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

theorem vanish {u v : ℕ → ℝ} (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |u n| ≤ v n) : Tendsto u atTop (𝓝 0) :=
  (tendsto_zero_iff_abs_tendsto_zero _).mpr
    (tendsto_const_nhds.squeeze' hv (.of_forall fun _ => abs_nonneg _) h)

theorem ae_distinct (x : ℝ) : ∀ᵐ y : ℝ ∂volume, y ≠ x := by
  rw [ae_iff]
  simp

theorem slide {a b : ℕ → ℝ} {S T : Set ℝ} {F : ℕ → ℝ → ℝ} {f C : ℝ → ℝ}
    (hs : MeasurableSet S) (hC : IntegrableOn C S) (hT : MeasurableSet T) (hS : T ⊆ S)
    (h : ∀ᶠ n in atTop, a n ≤ b n ∧ Ioc (a n) (b n) ⊆ S ∧
      ContinuousOn (F n) (Icc (a n) (b n)) ∧ ∀ x ∈ Ioc (a n) (b n), |F n x| ≤ C x)
    (hc : ∀ x ∈ S, 0 ≤ C x)
    (hx : ∀ᵐ x ∂volume.restrict S, ∀ᶠ n in atTop, x ∈ Ioc (a n) (b n) ↔ x ∈ T)
    (hf : ∀ x ∈ T, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in a n..b n, F n x) atTop (𝓝 (∫ x in T, f x)) := by
  have hh : Tendsto (fun n => ∫ x in S, (Ioc (a n) (b n)).indicator (F n) x) atTop
      (𝓝 (∫ x in S, T.indicator f x)) := by
    refine tendsto_integral_filter_of_dominated_convergence C ?_ ?_ hC ?_
    · filter_upwards [h] with n hn
      exact (((hn.2.2.1.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).aestronglyMeasurable.restrict
    · filter_upwards [h] with n hn
      filter_upwards [ae_restrict_mem (s := S) (μ := volume) hs] with x he
      rw [Real.norm_eq_abs]
      by_cases hp : x ∈ Ioc (a n) (b n)
      · rw [indicator_of_mem hp]
        exact hn.2.2.2 _ hp
      rw [indicator_of_notMem hp,abs_zero]
      exact hc x he
    · filter_upwards [hx] with x he
      by_cases hp : x ∈ T
      · rw [indicator_of_mem hp]
        exact (hf x hp).congr' (he.mono fun _ hv => (indicator_of_mem (hv.mpr hp) _).symm)
      rw [indicator_of_notMem hp]
      exact tendsto_const_nhds.congr' (he.mono fun _ hv =>
        (indicator_of_notMem (mt hv.mp hp) _).symm)
  rw [setIntegral_indicator hT,inter_eq_self_of_subset_right hS] at hh
  apply hh.congr'
  filter_upwards [h] with n hn
  rw [setIntegral_indicator measurableSet_Ioc,inter_eq_self_of_subset_right hn.2.1,
    intervalIntegral.integral_of_le hn.1]

def clip (m x : ℝ) := max (-m) (min m x)

theorem clipped {m x C : ℝ} (hm : 0 ≤ m) (hc : 0 ≤ C) (h : |x| ≤ C + m) :
    |clip m x| ≤ m ∧ |x-clip m x| ≤ C := by
  unfold clip
  simp only [abs_le] at *
  rcases le_total x (-m) with hx|hx
  · rw [min_eq_right (by linarith),max_eq_left hx]
    constructor <;> constructor <;> linarith
  rcases le_total x m with hy|hy
  · rw [min_eq_right hy,max_eq_right hx]
    constructor <;> constructor <;> linarith
  rw [min_eq_left hy,max_eq_right (by linarith)]
  constructor <;> constructor <;> linarith

theorem continuous_clip (m : ℝ) : Continuous (clip m) :=
  continuous_const.sup (continuous_const.inf continuous_id)

theorem move_left {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {a : ℕ → ℝ} {b M : ℝ}
    (hb : 0 ≤ b) (hm : 0 ≤ M) (ha : Tendsto a atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, 0 ≤ a n ∧ a n ≤ b ∧
      ContinuousOn (F n) (Icc (a n) b) ∧ ∀ x ∈ Ioc (a n) b, |F n x| ≤ M)
    (hf : ∀ x ∈ Ioc 0 b, Tendsto (fun n => F n x) atTop (𝓝 (f x))) :
    Tendsto (fun n => ∫ x in a n..b, F n x) atTop (𝓝 (∫ x in (0:ℝ)..b, f x)) := by
  rw [intervalIntegral.integral_of_le hb]
  refine slide (S := Ioc (0:ℝ) b) (C := fun _ => M) measurableSet_Ioc
    (integrableOn_const (by rw [Real.volume_Ioc]; finiteness)) measurableSet_Ioc
    (Set.Subset.refl _) ?_ (fun _ _ => hm) ?_ hf
  · filter_upwards [h] with n hn
    exact ⟨hn.2.1,Ioc_subset_Ioc_left hn.1,hn.2.2⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  filter_upwards [ha.eventually_lt_const hx.1] with n hn
  exact iff_of_true ⟨hn,hx.2⟩ hx

end HawkingRadiation.ReferenceWave
