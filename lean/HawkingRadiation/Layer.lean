import HawkingRadiation.LayerExterior

/-! # Smooth cold attainment of the mass--lapse inequality

The two quadratures are continuous down to δ = 0. At this limiting
parameter the radial inverse degenerates on the two constant leads,
but the quadratures still give the boundary values exactly.
-/

noncomputable section

open Set Real Filter MeasureTheory
open scoped Topology ContDiff

namespace HawkingRadiation.Layer
open Support

variable {l δ : ℝ} {ι : Type} [Paths ι] {i : ι}

theorem continuous_ci_charge : Continuous (fun d => ci (charge d)) := by
  have hc := continuous_charge
  have h : ∀ d, (2-charge d)^2 ≠ 0 :=
    fun d => pow_ne_zero _ (by linarith [(charge_mem d).2])
  unfold ci
  fun_prop (disch := assumption)

theorem continuous_q : Continuous (Function.uncurry q) := by
  have hc := continuous_ci_charge.comp (continuous_fst (Y := ℝ))
  have hs := smoothTransition.continuous.comp (continuous_snd (X := ℝ))
  exact hc.mul (continuous_const.sub hs)

theorem continuous_dq : Continuous (Function.uncurry dq) := by
  have hc := continuous_ci_charge.comp (continuous_fst (Y := ℝ))
  have hs := ((contDiff_infty_iff_deriv.mp smoothTransition.contDiff).2.continuous).comp
    (continuous_snd (X := ℝ))
  exact hc.neg.mul hs

theorem continuous_aux (hi : i ∈ Paths.domain) :
    Continuous (Function.uncurry (aux i)) := by
  have hx : Continuous (fun p : ℝ × ℝ => Paths.profile i (q p.1 p.2)) :=
    (Paths.smooth hi).continuousOn.comp_continuous continuous_q (fun _ => q_mem _ _)
  have hc := continuous_charge
  unfold Function.uncurry aux width
  fun_prop

theorem continuous_W (hi : i ∈ Paths.domain) :
    Continuous (Function.uncurry (W i)) := by
  have hq : Continuous (fun p : ℝ × ℝ => q p.1 p.2) := continuous_q
  have hx : Continuous (fun p : ℝ × ℝ => aux i p.1 p.2) := continuous_aux hi
  have hn : ∀ p : ℝ × ℝ, aux i p.1 p.2 ≠ 0 := fun p => by linarith [aux_gt hi p.1 p.2]
  have hD : Continuous (fun p : ℝ × ℝ => D (aux i p.1 p.2) (q p.1 p.2)) := by
    unfold D
    fun_prop (disch := assumption)
  exact continuous_dq.neg.div hD (fun p => (D_pos_aux (aux_gt hi p.1 p.2).le (q_mem _ _)).ne')

theorem continuous_T (hi : i ∈ Paths.domain) :
    Continuous (Function.uncurry (T i)) := by
  have hq : Continuous (fun p : ℝ × ℝ => q p.1 p.2) := continuous_q
  have hx : Continuous (fun p : ℝ × ℝ => aux i p.1 p.2) := continuous_aux hi
  have hn : ∀ p : ℝ × ℝ, aux i p.1 p.2 ≠ 0 := fun p => by linarith [aux_gt hi p.1 p.2]
  have hN : Continuous (fun p : ℝ × ℝ => N (aux i p.1 p.2) (q p.1 p.2)) := by
    unfold N
    fun_prop (disch := assumption)
  exact hN.neg.mul (continuous_W hi)

theorem continuous_A (hi : i ∈ Paths.domain) (u : ℝ) :
    Continuous (fun δ => A i δ u) :=
  Real.continuous_exp.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ := volume) (continuous_W hi) 1 u)

theorem continuous_B (hi : i ∈ Paths.domain) (u : ℝ) :
    Continuous (fun δ => B i δ u) :=
  (continuous_const.sub continuous_id).mul
    (Real.continuous_exp.comp (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (continuous_T hi) 0 u))

@[simp] theorem charge_zero : charge 0 = 0 :=
  charge_eq (by constructor <;> norm_num)

@[simp] theorem aux_zero (i : ι) (u : ℝ) : aux i 0 u = Paths.profile i (q 0 u) := by
  simp [aux, width]

theorem A_zero (hl : l ∈ Icc (59/100 : ℝ) (63/100)) : A l 0 0 = core l := by
  have h : (∫ v in (1:ℝ)..0, W l 0 v) = -G l (q 0 0) - -G l (q 0 1) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u => -G l (q 0 u))
      _ ((W_smooth hl 0).continuous.intervalIntegrable _ _)
    intro u _
    convert ((hasDerivAt_G hl (q_mem 0 u)).comp u (q_hasDeriv 0 u)).neg using 1
    · rfl
    rw [W, aux_zero, stationary_profile]
    ring
  simp only [A, h, q_left 0 (le_refl 0), charge_zero, ci_zero, q_right 0 (le_refl 1),
    G_zero, neg_zero, sub_zero, core]

theorem B_zero (hl : l ∈ Icc (59/100 : ℝ) (63/100)) : B l 0 1 = mass l := by
  let F : ℝ → ℝ := fun u => K l (q 0 u) + l * G l (q 0 u)
  have h : (∫ v in (0:ℝ)..1, T l 0 v) = F 1 - F 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      _ ((T_smooth hl 0).continuous.intervalIntegrable _ _)
    intro u _
    have hc := q_mem 0 u
    convert ((hasDerivAt_K hl hc).add ((hasDerivAt_G hl hc).const_mul l)).comp u
      (q_hasDeriv 0 u) using 1
    · rfl
    rw [T, W, aux_zero, stationary_profile, kappa]
    ring
  rw [B, h, mass]
  simp only [F, q_left 0 (le_refl 0), charge_zero, ci_zero, q_right 0 (le_refl 1),
    K_zero, G_zero, mul_zero, add_zero, zero_add, neg_zero, neg_add, sub_eq_add_neg]

/-- The extension outside the parameter interval is irrelevant to the
right-hand limit. Each member is a genuine exterior. -/
def family (hi : i ∈ Paths.domain) (δ : ℝ) : Exterior :=
  if h : δ ∈ Ioc (0 : ℝ) (1/4) then exterior hi h else
    exterior hi (δ := 1/4) (by constructor <;> norm_num)

theorem family_eq (hi : i ∈ Paths.domain) (hδ : δ ∈ Ioc (0 : ℝ) (1/4)) :
    family hi δ = exterior hi hδ := by
  rw [family, dite_eq_left hδ]

theorem family_small_temps (hi : i ∈ Paths.domain) :
    ∃ b : ℝ, 0 < b ∧ ∀ t ∈ Ioc (0:ℝ) b, ∃ δ ∈ Ioc (0:ℝ) (1/4), (family hi δ).τ = t := by
  let F : ℝ → ℝ := fun d => d * A i d 0
  have hf : Continuous F := continuous_id.mul (continuous_A hi 0)
  have he : F 0 = 0 := zero_mul _
  refine ⟨F (1/4), mul_pos (by norm_num) (exp_pos _), ?_⟩
  intro t ht
  obtain ⟨d,hd,hd'⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1/4 by norm_num) hf.continuousOn
    (show t ∈ Icc (F 0) (F (1/4)) by rw [he]; exact ⟨ht.1.le, ht.2⟩)
  have h : d ∈ Ioc (0:ℝ) (1/4) := ⟨hd.1.lt_of_ne (by
    intro h
    rw [← h, he] at hd'
    exact ht.1.ne hd'),hd.2⟩
  exact ⟨d, h, by rw [family_eq hi h, exterior_temperature]; exact hd'⟩

theorem attained (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ColdLimit (family hl) (𝓝[>] (0:ℝ)) (core l) (mass l) := by
  have he : ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioc (0 : ℝ) (1/4) :=
    Ioc_mem_nhdsGT (by norm_num)
  have ht : Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have ha := ((continuous_A hl 0).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  have hb := ((continuous_B hl 1).continuousAt (x := 0)).tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  rw [A_zero hl] at ha
  rw [B_zero hl] at hb
  refine ⟨?_, core_pos l, ?_, ?_⟩
  · have h := ht.mul ha
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [he] with d hd
    rw [family_eq hl hd, exterior_temperature]
  · refine ⟨fun d => 1+d, he.mono (fun d hd => by linarith [hd.1]), ?_, ?_⟩
    · simpa only [add_zero] using ht.const_add 1
    · apply ha.congr'
      filter_upwards [he] with d hd
      rw [family_eq hl hd]
      exact (core_region hl hd (r := 1+d) (by linarith [hd.1]) (by linarith [hd.2])).2.1.symm
  · have hi : Tendsto (fun d : ℝ => d⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    refine ⟨_, hi, hb.congr' ?_⟩
    filter_upwards [he, hi.eventually (eventually_ge_atTop (6:ℝ))] with d hd hd'
    rw [family_eq hl hd]
    exact (exterior_mass hl hd hd').symm

theorem supporting_equality (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    ColdLimit (family hl) (𝓝[>] (0:ℝ)) (core l) (mass l) ∧
      slack l (mass l) (core l) = 0 :=
  ⟨attained hl, candidate_contact l⟩

end HawkingRadiation.Layer
