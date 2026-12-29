import HawkingRadiation.Layer
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Quadratic control of the regularization

Both independent inputs to the two quadratures, the initial charge
and the radial opening, move by O(δ²). Compact smooth dependence thus
retains the first finite-temperature correction exactly.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ContDiff

namespace HawkingRadiation.Layer
open Support

variable {l δ : ℝ}

private abbrev Inputs := ℝ × ℝ × ℝ
private def cube : Set Inputs := Icc 0 (1/4) ×ˢ (Icc 0 (1/16) ×ˢ Icc 0 1)
private def cq (p : Inputs) := p.1 * (1-smoothTransition p.2.2)
private def cx (l : ℝ) (p : Inputs) := X l (cq p) + p.2.1 * (p.2.2-1)
private def cw (l : ℝ) (p : Inputs) :=
  -(-p.1 * deriv smoothTransition p.2.2) / D (cx l p) (cq p)
private def ct (l : ℝ) (p : Inputs) := -N (cx l p) (cq p) * cw l p

private theorem cq_mem {p : Inputs} (hp : p ∈ cube) : cq p ∈ Icc (0:ℝ) (1/4) :=
  ⟨mul_nonneg hp.1.1 (sub_nonneg.mpr (smoothTransition.le_one _)),
    (mul_le_of_le_one_right hp.1.1 (sub_le_self _ (smoothTransition.nonneg _))).trans hp.1.2⟩

private theorem cx_gt (hl : l ∈ Icc (59/100 : ℝ) (63/100)) {p : Inputs} (hp : p ∈ cube) :
    2 < cx l p := by
  unfold cx
  linarith only [(X_mem hl (cq_mem hp)).1, hp.2.1.2, mul_nonneg hp.2.1.1 hp.2.2.1]

private theorem pair_smooth (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ContDiffOn ℝ ∞ (fun p => (cw l p, ct l p)) cube := by
  have hq : ContDiff ℝ ∞ cq := by unfold cq; fun_prop
  have hX : ContDiffOn ℝ ∞ (fun p => X l (cq p)) cube := by
    have h := contDiffOn_X.comp (contDiffOn_const.prodMk hq.contDiffOn)
      (show MapsTo (fun p => (l,cq p)) cube params from fun _ hp => ⟨hl, cq_mem hp⟩)
    simpa only [Function.comp_def] using! h
  have hx : ContDiffOn ℝ ∞ (cx l) cube := by
    unfold cx
    exact hX.add (by fun_prop)
  have hn : ∀ p ∈ cube, cx l p ≠ 0 := fun p hp => by linarith [cx_gt hl hp]
  have hD : ContDiffOn ℝ ∞ (fun p => D (cx l p) (cq p)) cube := by
    unfold D
    fun_prop (disch := assumption)
  have hN : ContDiffOn ℝ ∞ (fun p => N (cx l p) (cq p)) cube := by
    unfold N
    fun_prop (disch := assumption)
  have hs : ContDiff ℝ ∞ (deriv smoothTransition) :=
    (contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2
  have hw : ContDiffOn ℝ ∞ (cw l) cube := by
    have h : ContDiff ℝ ∞ (fun p : Inputs => -(-p.1 * deriv smoothTransition p.2.2)) := by
      fun_prop
    exact h.contDiffOn.div hD (fun p hp => (D_pos_aux (cx_gt hl hp).le (cq_mem hp)).ne')
  exact hw.prodMk (hN.neg.mul hw)

private def inputs (δ u : ℝ) : Inputs := (ci (charge δ),width δ,u)

private theorem inputs_mem (δ : ℝ) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : inputs δ u ∈ cube :=
  ⟨⟨(ci_mem (charge_mem δ)).1.le, (ci_mem (charge_mem δ)).2⟩, width_bounds δ, hu⟩

private theorem inputs_dist (hδ : δ ∈ Icc (0:ℝ) (1/4)) (u : ℝ) :
    dist (inputs δ u) (inputs 0 u) ≤ δ^2 := by
  have hc : |ci δ - 1/4| ≤ δ^2 := by
    rw [abs_of_nonpos (sub_nonpos.mpr (ci_mem hδ).2)]
    have he : -(ci δ-1/4) = δ^2 / (4*(2-δ)^2) := by
      have h : 0 < 2-δ := by linarith [hδ.2]
      unfold ci
      field_simp
      ring
    rw [he]
    exact div_le_self (sq_nonneg _) (by nlinarith [hδ.2])
  simp only [inputs, Prod.dist_eq, charge_eq hδ, charge_zero, ci_zero, width,
    Real.dist_eq, sub_self, abs_zero, zero_pow (show 2 ≠ 0 by decide), sub_zero,
    abs_of_nonneg (sq_nonneg δ)]
  exact max_le hc (max_le le_rfl (sq_nonneg δ))

private theorem integrand_rate (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ δ ∈ Icc (0:ℝ) (1/4), ∀ u ∈ Icc (0:ℝ) 1,
      |W l δ u - W l 0 u| ≤ k*δ^2 ∧ |T l δ u - T l 0 u| ≤ k*δ^2 := by
  obtain ⟨k,hk⟩ := (pair_smooth hl).exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _)))
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))
  refine ⟨k, k.coe_nonneg, ?_⟩
  intro δ hδ u hu
  have h := (hk.dist_le_mul _ (inputs_mem δ hu) _ (inputs_mem 0 hu)).trans
    (mul_le_mul_of_nonneg_left (inputs_dist hδ u) k.coe_nonneg)
  have he (d : ℝ) : cw l (inputs d u) = W l d u ∧ ct l (inputs d u) = T l d u := by
    rw [T, W, aux_eq_shape l d hu.1]
    exact ⟨rfl,rfl⟩
  simp only [Prod.dist_eq, Real.dist_eq, (he δ).1, (he δ).2, (he 0).1, (he 0).2, max_le_iff] at h
  exact h

private theorem integral_rate {F G : ℝ → ℝ} {a b k : ℝ}
    (hf : Continuous F) (hg : Continuous G) (hab : uIcc a b = Icc (0:ℝ) 1)
    (hd : |b-a| = 1) (h : ∀ u ∈ Icc (0:ℝ) 1, |F u-G u| ≤ k) :
    |(∫ u in a..b, F u) - (∫ u in a..b, G u)| ≤ k := by
  rw [← intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (hg.intervalIntegrable _ _),
    ← Real.norm_eq_abs]
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := k) (f := fun u => F u-G u) (by
      intro u hu
      rw [Real.norm_eq_abs]
      apply h
      rw [← hab]
      exact uIoc_subset_uIcc hu)
  rwa [hd, mul_one] at hi

private theorem exp_rate_aux {x y : ℝ} (hx : x ≤ 0) :
    exp x - exp y ≤ |x-y| := by
  have h := (le_div_iff₀ (exp_pos x)).mp
    (show y-x+1 ≤ exp y / exp x by rw [← exp_sub]; exact add_one_le_exp _)
  have h' := mul_le_mul (le_abs_self (x-y)) (exp_le_one_iff.mpr hx) (exp_pos _).le
    (abs_nonneg _)
  linarith only [h,h']

private theorem exp_rate {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have h := exp_rate_aux (y := x) hy
  rw [abs_sub_comm] at h
  exact abs_le.mpr ⟨by linarith only [h], exp_rate_aux hx⟩

private theorem W_rev_nonpos (hl : l ∈ Icc (59/100 : ℝ) (63/100)) (δ : ℝ) :
    (∫ v in (1:ℝ)..0, W l δ v) ≤ 0 := by
  rw [intervalIntegral.integral_symm]
  exact neg_nonpos.mpr (intervalIntegral.integral_nonneg zero_le_one (fun u _ => W_nonneg hl δ u))

theorem quadratic_rates (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ δ ∈ Icc (0:ℝ) (1/4),
      |A l δ 0 - core l| ≤ k*δ^2 ∧
      |B l δ 1 - mass l * (1-δ/2)| ≤ 2*k*δ^2 := by
  obtain ⟨k, hk, h⟩ := integrand_rate hl
  refine ⟨k,hk,?_⟩
  intro δ hδ
  rw [← A_zero hl, ← B_zero hl]
  constructor
  · have hi := integral_rate (W_smooth hl δ).continuous (W_smooth hl 0).continuous
      (uIcc_of_ge (show (0:ℝ) ≤ 1 by norm_num)) (by norm_num) (fun u hu => (h δ hδ u hu).1)
    exact (exp_rate (W_rev_nonpos hl δ) (W_rev_nonpos hl 0)).trans hi
  · have hi := integral_rate (T_smooth hl δ).continuous (T_smooth hl 0).continuous
      (uIcc_of_le (show (0:ℝ) ≤ 1 by norm_num)) (by norm_num) (fun u hu => (h δ hδ u hu).2)
    have he := (exp_rate (T_integral_nonpos hl δ) (T_integral_nonpos hl 0)).trans hi
    have hd : |2-δ| ≤ 2 := abs_le.mpr ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
    unfold B
    rw [show (2-0)*exp (∫ v in (0:ℝ)..1, T l 0 v)*(1-δ/2) =
      (2-δ)*exp (∫ v in (0:ℝ)..1, T l 0 v) by ring, ← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul hd he (abs_nonneg _) (by norm_num)

/-- The rates in terms of physical temperature. The two values on the
left are the actual horizon lapse and the mass on the vacuum exterior. -/
theorem temperature_rates (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ∃ k : ℝ, 0 ≤ k ∧ ∀ δ ∈ Ioc (0:ℝ) (1/4),
      let e := family hl δ
      |e.A 1 - core l| ≤ k*e.τ^2 ∧
      |e.Mg 6 - mass l * (1-e.τ/(2*core l))| ≤ k*e.τ^2 := by
  obtain ⟨k,hk,h⟩ := quadratic_rates hl
  obtain ⟨d, _, hd⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1/4 by norm_num)) (continuous_A hl 0).continuousOn
  have ha : 0 < A l d 0 := exp_pos _
  have hc := core_pos l
  have hm := mass_pos l
  let M := 2*k + mass l*k/(2*core l)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M/(A l d 0)^2, by positivity, ?_⟩
  intro δ hδ
  have hδ' := Ioc_subset_Icc_self hδ
  obtain ⟨h₁,h₂⟩ := h δ hδ'
  have h₃ : M*δ^2 ≤ M/(A l d 0)^2 * (δ*A l δ 0)^2 := by
    rw [mul_pow]
    have h₄ : (A l d 0)^2 ≤ (A l δ 0)^2 := pow_le_pow_left₀ ha.le (hd hδ') 2
    calc
      M*δ^2 = M/(A l d 0)^2 * (δ^2 * (A l d 0)^2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₄ (sq_nonneg _))
        (by positivity)
  have hkM : k ≤ M := by
    unfold M
    linarith only [hk, show 0 ≤ mass l*k/(2*core l) by positivity]
  dsimp only
  rw [family_eq hl hδ, exterior_temperature, exterior_mass hl hδ (le_refl 6)]
  have he : (exterior hl hδ).A 1 = A l δ 0 :=
    (core_region hl hδ zero_lt_one (by norm_num)).2.1
  rw [he]
  refine ⟨h₁.trans ((mul_le_mul_of_nonneg_right hkM (sq_nonneg _)).trans h₃), ?_⟩
  have hδ₀ := hδ.1
  have hδ₁ : δ ≤ 1 := by linarith [hδ.2]
  have h₄ : |mass l * δ * (A l δ 0-core l)/(2*core l)| ≤ mass l*k/(2*core l)*δ^2 := by
    rw [abs_div, abs_mul, abs_of_pos (mul_pos hm hδ₀), abs_of_pos (by positivity : 0 < 2*core l)]
    have hb := mul_le_mul_of_nonneg_left h₁ (mul_pos hm hδ₀).le
    have hh := mul_le_mul_of_nonneg_left hδ₁ (show 0 ≤ mass l*k*δ^2 by positivity)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith only [hb, hh]) (by positivity)
  apply le_trans _ h₃
  have hid : B l δ 1 - mass l * (1-δ*A l δ 0/(2*core l)) =
      (B l δ 1 - mass l*(1-δ/2)) + mass l * δ * (A l δ 0-core l)/(2*core l) := by
    field_simp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by unfold M; linarith only [h₂,h₄])

end HawkingRadiation.Layer
