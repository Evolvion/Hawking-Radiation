import HawkingRadiation.Support
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # The two calibration integrals

The integrands are continuously extended by constants in the charge variable.
This makes the usual derivatives valid even at the two endpoints.
-/

noncomputable section

open Set MeasureTheory

namespace HawkingRadiation.Support

variable {l m c : ℝ}

/-- Projection onto the allowed interval of charges. -/
def charge (v : ℝ) : ℝ := max 0 (min v (1/4))

theorem charge_mem (v : ℝ) : charge v ∈ Icc (0 : ℝ) (1/4) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem charge_eq (hc : c ∈ Icc (0 : ℝ) (1/4)) : charge c = c := by
  rw [charge, min_eq_left hc.2, max_eq_right hc.1]

theorem continuous_charge : Continuous charge := by
  unfold charge
  fun_prop

def K (l c : ℝ) : ℝ := ∫ v in (0:ℝ)..c, kappa l (charge v)

def G (l c : ℝ) : ℝ := ∫ v in (0:ℝ)..c, 1 / D (X l (charge v)) (charge v)

@[simp] theorem K_zero (l : ℝ) : K l 0 = 0 := by simp [K]

@[simp] theorem G_zero (l : ℝ) : G l 0 = 0 := by simp [G]

theorem continuous_K_integrand (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    Continuous (fun v => kappa l (charge v)) := by
  have hp : Continuous (fun v => (l, charge v)) := continuous_const.prodMk continuous_charge
  have h := continuousOn_kappa.comp_continuous hp (fun v => ⟨hl, charge_mem v⟩)
  simpa only [Function.comp_def] using! h

theorem continuous_G_integrand (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    Continuous (fun v => 1 / D (X l (charge v)) (charge v)) := by
  have hp : Continuous (fun v => (l, charge v)) := continuous_const.prodMk continuous_charge
  have h := continuousOn_inv_D_X.comp_continuous hp (fun v => ⟨hl, charge_mem v⟩)
  simpa only [Function.comp_def] using! h

theorem hasDerivAt_K (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : HasDerivAt (K l) (kappa l c) c := by
  simpa only [K, charge_eq hc] using!
    ((continuous_K_integrand hl).integral_hasStrictDerivAt 0 c).hasDerivAt

theorem hasDerivAt_G (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) : HasDerivAt (G l) (1 / D (X l c) c) c := by
  simpa only [G, charge_eq hc] using!
    ((continuous_G_integrand hl).integral_hasStrictDerivAt 0 c).hasDerivAt

/-- On the integration interval the clamping can be removed. -/
theorem K_eq_integral (l : ℝ) (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    K l c = ∫ v in (0:ℝ)..c, kappa l v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hc.1]
  intro v hv
  simp only [charge_eq (show v ∈ Icc 0 (1/4 : ℝ) from ⟨hv.1, hv.2.trans hc.2⟩)]

theorem G_eq_integral (l : ℝ) (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    G l c = ∫ v in (0:ℝ)..c, 1 / D (X l v) v := by
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le hc.1]
  intro v hv
  simp only [charge_eq (show v ∈ Icc 0 (1/4 : ℝ) from ⟨hv.1, hv.2.trans hc.2⟩)]

theorem D_upper {x : ℝ} (hc : c ∈ Icc (0 : ℝ) (1/4))
    (hx : x ∈ Icc (23/10 : ℝ) (29/10)) : D x c ≤ 20 := by
  have hx0 : 0 < x := by linarith [hx.1]
  have h₁ := mul_nonneg (sub_nonneg.mpr hx.2) (show 0 ≤ 4*x+33/5 by positivity)
  have h₂ := mul_nonneg hc.1 (sub_nonneg.mpr hx.1)
  unfold D
  linarith only [h₁, h₂, hc.2, show 0 ≤ 8*c^2/x by positivity]

theorem inv_D_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    1/20 ≤ 1 / D (X l c) c ∧ 1 / D (X l c) c ≤ 50/483 := by
  have hx := X_mem hl hc
  constructor
  · apply (le_div_iff₀ (D_X_pos hl hc)).mpr
    linarith only [D_upper hc ⟨hx.1.le, hx.2.le⟩]
  · apply (div_le_iff₀ (D_X_pos hl hc)).mpr
    linarith only [D_lower hc hx.1.le]

private theorem integral_bounds {f : ℝ → ℝ} {a b : ℝ} (hc : 0 ≤ c)
    (hf : Continuous f) (h : ∀ v, a ≤ f v ∧ f v ≤ b) :
    c*a ≤ (∫ v in (0:ℝ)..c, f v) ∧ (∫ v in (0:ℝ)..c, f v) ≤ c*b := by
  have hi := hf.intervalIntegrable (0 : ℝ) c (μ := volume)
  have hl := intervalIntegral.integral_mono_on hc intervalIntegrable_const hi (fun v _ => (h v).1)
  have hu := intervalIntegral.integral_mono_on hc hi intervalIntegrable_const (fun v _ => (h v).2)
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using And.intro hl hu

theorem K_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hc : 0 ≤ c) :
    c*(11/100) ≤ K l c ∧ K l c ≤ c*(81/500) := by
  apply integral_bounds hc (continuous_K_integrand hl)
  intro v
  have h := kappa_bounds hl (charge_mem v)
  exact ⟨h.1.le, h.2.le⟩

theorem G_bounds (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (hc : 0 ≤ c) :
    c*(1/20) ≤ G l c ∧ G l c ≤ c*(50/483) :=
  integral_bounds hc (continuous_G_integrand hl) (fun v => inv_D_bounds hl (charge_mem v))

private theorem continuous_integral (f : ℝ → ℝ → ℝ)
    (hf : ContinuousOn (fun p : ℝ × ℝ => f p.1 p.2) params)
    (hb : ∀ p ∈ params, ‖f p.1 p.2‖ ≤ 1) (c : ℝ) :
    ContinuousOn (fun l => ∫ v in (0:ℝ)..c, f l (charge v)) (Icc (59/100 : ℝ) (63/100)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let L := Icc (59/100 : ℝ) (63/100)
  let F : L → ℝ → ℝ := fun l v => f l.val (charge v)
  change Continuous (fun l : L => ∫ v in (0:ℝ)..c, F l v)
  refine intervalIntegral.continuous_of_dominated_interval (F := F)
    (bound := fun _ => (1 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
  · intro l
    have hp : Continuous (fun v => (l.val, charge v)) := continuous_const.prodMk continuous_charge
    have h := hf.comp_continuous hp (fun v => ⟨l.property, charge_mem v⟩)
    exact h.aestronglyMeasurable
  · intro l
    exact Filter.Eventually.of_forall (fun v _ => hb (l.val, charge v) ⟨l.property, charge_mem v⟩)
  · apply Filter.Eventually.of_forall
    intro v _
    have hp : Continuous (fun l : L => (l.val, charge v)) :=
      continuous_subtype_val.prodMk continuous_const
    exact hf.comp_continuous hp (fun l => ⟨l.property, charge_mem v⟩)

theorem continuousOn_K (c : ℝ) :
    ContinuousOn (fun l => K l c) (Icc (59/100 : ℝ) (63/100)) := by
  apply continuous_integral kappa continuousOn_kappa _ c
  intro p hp
  have h := kappa_bounds hp.1 hp.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1] : 0 ≤ kappa p.1 p.2)]
  linarith [h.2]

theorem continuousOn_G (c : ℝ) :
    ContinuousOn (fun l => G l c) (Icc (59/100 : ℝ) (63/100)) := by
  apply continuous_integral (fun l v => 1 / D (X l v) v) continuousOn_inv_D_X _ c
  intro p hp
  have h := inv_D_bounds hp.1 hp.2
  rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [h.1] : 0 ≤ 1 / D (X p.1 p.2) p.2)]
  linarith [h.2]

/-- A support at one parameter can be tested at the other parameter's root. -/
theorem kappa_tangent (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hm : m ∈ Icc (59/100 : ℝ) (63/100)) (hc : c ∈ Icc (0 : ℝ) (1/4)) :
    kappa l c + (l-m) * (1 / D (X l c) c) ≤ kappa m c := by
  have hd := D_X_pos hl hc
  have hs := supporting hm hc (show 1/2 ≤ X l c by linarith [(X_mem hl hc).1])
  apply le_of_mul_le_mul_right _ hd
  rw [add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne', kappa_mul_D hl hc]
  linarith only [hs]

/-- The integrated supporting inequalities give the envelope relation
without exchanging differentiation and integration. -/
theorem K_tangent (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hm : m ∈ Icc (59/100 : ℝ) (63/100)) (hc : 0 ≤ c) :
    K l c + (l-m) * G l c ≤ K m c := by
  have hi := (continuous_K_integrand hl).intervalIntegrable 0 c (μ := volume)
  have hj := ((continuous_const (y := l-m)).mul (continuous_G_integrand hl)).intervalIntegrable
    0 c (μ := volume)
  have hk := (continuous_K_integrand hm).intervalIntegrable 0 c (μ := volume)
  have h := intervalIntegral.integral_mono_on hc (hi.add hj) hk
    (fun v _ => kappa_tangent hl hm (charge_mem v))
  rw [intervalIntegral.integral_add hi hj] at h
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul] at h
  exact h

theorem G_antitone (hc : 0 ≤ c) :
    AntitoneOn (fun l => G l c) (Icc (59/100 : ℝ) (63/100)) := by
  intro l hl m hm h
  rcases h.eq_or_lt with rfl | hlt
  · exact le_rfl
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    linarith only [K_tangent hl hm hc, K_tangent hm hl hc]

end HawkingRadiation.Support
