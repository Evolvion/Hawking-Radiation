import HawkingRadiation.TransitionCriterionPositive
import HawkingRadiation.TransitionCriterionBump

/-! # Testing the first variation along realized physical directions -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Response

variable {a b τ ε B C : ℝ} {e : Exterior} {U V c d : ℝ → ℝ}

theorem realization_error (he : Localized e a b)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hc : Continuous c) (hd : Continuous d)
    (hu : ∀ s ∈ Ici (1:ℝ), radial e s = ε*c s)
    (hv : (∫ s in Icc a b, |tangential e s - ε*d s|) ≤ C*ε^2)
    (hb : 0 ≤ B) (hB : ∀ s ∈ Icc a b, |V s| ≤ B) :
    |firstVariation e a b U V - ε * (∫ s in Icc a b, U s*c s + V s*d s)| ≤ B*(C*ε^2) := by
  have hs : Icc a b ⊆ Ici (1:ℝ) := fun _ h => he.start.le.trans h.1
  have h₁ : IntegrableOn (fun s => U s*radial e s + V s*tangential e s) (Icc a b) :=
    ((hU.mul (he.cr.mono hs)).add (hV.mul (he.ct.mono hs))).integrableOn_Icc
  have h₂ : IntegrableOn (fun s => U s*c s + V s*d s) (Icc a b) :=
    ((hU.mul hc.continuousOn).add (hV.mul hd.continuousOn)).integrableOn_Icc
  have h₃ : IntegrableOn (fun s => |tangential e s - ε*d s|) (Icc a b) :=
    ((he.ct.mono hs).sub (continuousOn_const.mul hd.continuousOn)).abs.integrableOn_Icc
  rw [firstVariation,← integral_const_mul,← integral_sub h₁ (h₂.const_mul _),← Real.norm_eq_abs]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv hb)
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (h₃.const_mul _) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s h
  rw [Real.norm_eq_abs,hu s (hs h),
    show U s*(ε*c s)+V s*tangential e s-ε*(U s*c s+V s*d s) =
      V s*(tangential e s-ε*d s) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_right (hB s h) (abs_nonneg _)

theorem realization_size_error (he : Localized e a b)
    (hc : Continuous c) (hd : Continuous d)
    (hu : ∀ s ∈ Ici (1:ℝ), radial e s = ε*c s)
    (hv : (∫ s in Icc a b, |tangential e s - ε*d s|) ≤ C*ε^2) :
    |size e a b - ε * (∫ s in Icc a b, c s + d s)| ≤ C*ε^2 := by
  have hh := realization_error he (continuousOn_const (c := (1:ℝ)))
    (continuousOn_const (c := (1:ℝ))) hc hd hu hv zero_le_one (fun _ _ => by norm_num)
  simpa only [firstVariation,one_mul,size] using hh

private theorem descent_arithmetic {X Y m D w δ η ξ : ℝ}
    (hX : 0 < X) (hY : Y < 0) (hδ : δ = -Y/(4*X)) (hε : 0 < ε)
    (hm₁ : |m - ε*X| ≤ C*ε^2) (hm₂ : |D - ε*Y| ≤ B*(C*ε^2))
    (hc : C*ε < X) (hd : B*C*ε < -Y/2)
    (hη : 2*X*ε < η) (hξ : 2*X*ε < ξ)
    (hw : 0 < m → m ≤ ξ → |w - D| ≤ δ*m) :
    0 < m ∧ m < η ∧ w < 0 := by
  have h₁ := mul_lt_mul_of_pos_right hc hε
  have h₂ := mul_lt_mul_of_pos_right hd hε
  have hp : 0 < m := by linarith only [h₁,(abs_le.mp hm₁).1]
  have hu : m < 2*X*ε := by linarith only [h₁,(abs_le.mp hm₁).2]
  have hh := (abs_le.mp (hw hp (hu.trans hξ).le)).2
  have hd' : δ*m ≤ -Y/2*ε := by
    rw [hδ,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hu.le (neg_nonneg.mpr hY.le)]
  exact ⟨hp,hu.trans hη,by linarith only [h₂,hh,hd',(abs_le.mp hm₂).2]⟩

theorem VariationLaw.direction_descent (law : VariationLaw τ a b U V)
    (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hU : ContinuousOn U (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hc : ContDiff ℝ ∞ c) (hd : ContDiff ℝ ∞ d)
    (hp : ∀ s, 0 ≤ c s ∧ 0 ≤ d s) (hs : ∀ s, s ∉ Icc a b → c s = 0 ∧ d s = 0)
    (hX : 0 < (∫ s in Icc a b, c s + d s))
    (hY : (∫ s in Icc a b, U s*c s + V s*d s) < 0) :
    ∀ η : ℝ, 0 < η → ∃ e : Exterior,
      Layer.Smooth e ∧ e.finiteMass ∧ Localized e a b ∧ e.τ = τ ∧
      0 < size e a b ∧ size e a b < η ∧ sphericalPower e < Charged.power τ := by
  intro η hη
  let X := ∫ s in Icc a b, c s + d s
  let Y := ∫ s in Icc a b, U s*c s + V s*d s
  let δ := -Y/(4*X)
  have hδ : 0 < δ := div_pos (neg_pos.mpr hY) (mul_pos (by norm_num) hX)
  obtain ⟨ξ,hξ,hh⟩ := law δ hδ
  obtain ⟨C,_,he⟩ := realize_controls ha hab hτ hc hd hp hs
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  let B := |M|
  have hB (s : ℝ) (h : s ∈ Icc a b) : |V s| ≤ B := by
    rw [← Real.norm_eq_abs]
    exact (hM s h).trans (le_abs_self _)
  have hz (D : ℝ) : Tendsto (fun ε : ℝ => D*ε) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
      (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul D
  have hw : 0 < -Y/2 := half_pos (neg_pos.mpr hY)
  obtain ⟨ε,hε,⟨e,h₁,h₂,h₃,h₄,hu,hv⟩,hq,hr,ht,ht'⟩ :=
    (eventually_mem_nhdsWithin.and (he.and (((hz C).eventually_lt_const hX).and
      (((hz (B*C)).eventually_lt_const hw).and (((hz (2*X)).eventually_lt_const hη).and
      ((hz (2*X)).eventually_lt_const hξ)))))).exists
  have hm := realization_size_error h₃ hc.continuous hd.continuous hu hv
  have hv' := realization_error h₃ hU hV hc.continuous hd.continuous hu hv (abs_nonneg M) hB
  obtain ⟨hm₀,hm₁,hP⟩ := descent_arithmetic hX hY (δ := δ) rfl hε hm hv' hq hr ht ht'
    (hh e h₃ h₄)
  exact ⟨e,h₁,h₂,h₃,h₄,hm₀,hm₁,sub_neg.mp hP⟩

end HawkingRadiation.Response
