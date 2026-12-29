import HawkingRadiation.StabilityQualitative

/-! # Moving cuts for an arbitrary equality case -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Stability HawkingRadiation.Uniform

theorem Cold.optimal_limit {e : ℕ → Exterior} (h : Cold e)
    (he : Tendsto (slope e (sphericalPower ∘ e)) atTop (𝓝 sigmaStar)) :
    ColdLimit e atTop AStar muStar := by
  obtain ⟨hc,hm,_⟩ := h.rigidity he
  have ht : Tendsto (horizonScale ∘ e) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hc.cold,.of_forall fun _ => horizonScale_pos _⟩
  refine ⟨h,AStar_pos,⟨fun n => 1+horizonScale (e n),?_,?_,hc.moving⟩,
    ⟨fun n => 1/horizonScale (e n),?_,hm _ zero_lt_one⟩⟩
  · exact .of_forall fun _ => lt_add_of_pos_right _ (horizonScale_pos _)
  · simpa only [add_zero,Function.comp_def] using hc.cold.const_add 1
  simpa only [one_div,Function.comp_def] using (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).comp ht

namespace ColdLimit

variable {e : ℕ → Exterior} {a m : ℝ} (h : ColdLimit e atTop a m)

/-- Distance of the supplied inner cut from the horizon. -/
def offset (n : ℕ) : ℝ := h.inner.choose n - 1

theorem offset_pos : ∀ᶠ n in atTop, 0 < h.offset n :=
  h.inner.choose_spec.1.mono fun _ hx => sub_pos.mpr hx

theorem offset_limit : Tendsto h.offset atTop (𝓝 0) := by
  simpa only [sub_self,offset,show h.offset = fun n => h.inner.choose n - 1 from rfl] using h.inner.choose_spec.2.1.sub_const 1

theorem moving : Tendsto (fun n => (e n).A (1+h.offset n)) atTop (𝓝 a) := by
  simp only [offset,add_sub_cancel]
  exact h.inner.choose_spec.2.2

include h in
theorem temperatures : Tendsto (fun n => (e n).τ) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨h.temperature,Eventually.of_forall fun n => (e n).temperature.1⟩

end ColdLimit
end HawkingRadiation
