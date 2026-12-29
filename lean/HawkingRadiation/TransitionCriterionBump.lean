import HawkingRadiation.TransitionRealize

/-! # Testing a negative response with a smooth direction

Continuity on the closed annulus allows a negative endpoint value
to be tested by a bump supported strictly in the open annulus.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response

variable {a b s : ℝ} {U V : ℝ → ℝ}

theorem negative_bump (hab : a < b) (hU : ContinuousOn U (Icc a b))
    (hs : s ∈ Icc a b) (hn : U s < 0) :
    ∃ B : ℝ → ℝ, ContDiff ℝ ∞ B ∧ (∀ r, 0 ≤ B r) ∧ (∀ r, r ∉ Ioo a b → B r = 0) ∧
      0 < (∫ r in Icc a b, B r) ∧ (∫ r in Icc a b, U r * B r) < 0 := by
  have : (𝓝[Ioo a b] s).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rwa [closure_Ioo hab.ne])
  have ht := ((hU s hs).mono Ioo_subset_Icc_self).tendsto
  obtain ⟨x,hx,hux⟩ := (eventually_mem_nhdsWithin.and (ht.eventually_lt_const hn)).exists
  have hi := isOpen_Ioo.mem_nhds hx
  have hc := hU.continuousAt (mem_of_superset hi Ioo_subset_Icc_self)
  have he : {r | U r < 0} ∈ 𝓝 x := hc.eventually_lt_const hux
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (inter_mem hi he)
  let B (r : ℝ) := smoothTransition (1-(r-x)^2/δ^2)
  have hB : ContDiff ℝ ∞ B := smoothTransition.contDiff.comp (by fun_prop :
      ContDiff ℝ ∞ (fun r : ℝ => 1-(r-x)^2/δ^2))
  have h₀ (r : ℝ) : 0 ≤ B r := smoothTransition.nonneg _
  have hx' : x ∈ Icc a b := Ioo_subset_Icc_self hx
  have hv : B x = 1 := smoothTransition.one_of_one_le (by simp)
  have hz (r : ℝ) (hr : r ∉ Metric.ball x δ) : B r = 0 := by
    rw [Metric.mem_ball,Real.dist_eq,not_lt] at hr
    apply smoothTransition.zero_of_nonpos
    rw [sub_nonpos,le_div_iff₀ (sq_pos_of_pos hδ),one_mul]
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hr 2
  refine ⟨B,hB,h₀,fun r h => hz r (fun h' => h (hd h').1),?_,?_⟩
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le]
    exact intervalIntegral.integral_pos hab hB.continuous.continuousOn
      (fun r _ => h₀ r) ⟨x,hx',by rw [hv]; exact zero_lt_one⟩
  · rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab.le,
      ← neg_pos,← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_pos hab (hU.mul hB.continuous.continuousOn).neg
      ?_ ⟨x,hx',by rw [hv,mul_one]; exact neg_pos.mpr hux⟩
    intro r _
    by_cases hr : r ∈ Metric.ball x δ
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
        (show U r < 0 from (hd hr).2).le (h₀ r))
    rw [hz r hr,mul_zero,neg_zero]

theorem negative_direction (hab : a < b) (hU : ContinuousOn U (Icc a b))
    (hV : ContinuousOn V (Icc a b)) (hn : ∃ s ∈ Icc a b, U s < 0 ∨ V s < 0) :
    ∃ c d : ℝ → ℝ, ContDiff ℝ ∞ c ∧ ContDiff ℝ ∞ d ∧
      (∀ s, 0 ≤ c s ∧ 0 ≤ d s) ∧ (∀ s, s ∉ Icc a b → c s = 0 ∧ d s = 0) ∧
      0 < (∫ s in Icc a b, c s + d s) ∧
      (∫ s in Icc a b, U s*c s + V s*d s) < 0 := by
  obtain ⟨s,hs,h|h⟩ := hn
  · obtain ⟨B,hB,h₀,hz,hp,hn'⟩ := negative_bump hab hU hs h
    refine ⟨B,fun _ => 0,hB,contDiff_const,fun s => ⟨h₀ s,le_rfl⟩,
      fun s h => ⟨hz s (fun h' => h (Ioo_subset_Icc_self h')),rfl⟩,?_,?_⟩
    · simpa only [add_zero] using hp
    · simpa only [mul_zero,add_zero] using hn'
  · obtain ⟨B,hB,h₀,hz,hp,hn'⟩ := negative_bump hab hV hs h
    refine ⟨fun _ => 0,B,contDiff_const,hB,fun s => ⟨le_rfl,h₀ s⟩,
      fun s h => ⟨rfl,hz s (fun h' => h (Ioo_subset_Icc_self h'))⟩,?_,?_⟩
    · simpa only [zero_add] using hp
    · simpa only [mul_zero,zero_add] using hn'

end HawkingRadiation.Response
