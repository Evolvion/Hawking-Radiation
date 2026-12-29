import HawkingRadiation.FreedomCoreQuad

/-! # Uniform controls on the thin layer -/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom
open HawkingRadiation.Freedom.Inner
variable {δ γ ε r : ℝ}

theorem cube_small (hd : δ ∈ Ioc (0:ℝ) (1/100)) : δ^3 ≤ δ/10000 := by
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.1.le hd.2 2) hd.1.le]

theorem edge_lt (hd : 0 < δ) : edge δ < join δ := by
  unfold edge join
  linarith [pow_pos hd 3]

theorem join_bounds (hd : δ ∈ Ioc (0:ℝ) (1/100)) : join δ ∈ Ioc (1:ℝ) (11/10) := by
  unfold join
  exact ⟨lt_add_of_pos_right _ (pow_pos hd.1 3),by linarith [cube_small hd,hd.2]⟩

namespace LayerData

variable (h : LayerData δ γ ε)
include h

theorem temp_bounds : δ/2 ≤ ε ∧ ε ≤ γ ∧ ε ≤ 2*δ :=
  ⟨by linarith [h.temp.1,cube_small h.range,h.range.1],h.temp.2.trans h.lapse.1,
    by linarith [h.temp.2,cube_small h.range,h.range.1]⟩

theorem pos : 0 < ε := (half_pos h.range.1).trans_le h.temp_bounds.1

theorem A_bounds (r : ℝ) : ε ≤ A δ γ r ∧ A δ γ r ≤ 1 := by
  have hh := sub_nonneg.mpr h.lapse.2
  unfold A
  exact ⟨h.temp_bounds.2.1.trans (le_add_of_nonneg_right
    (mul_nonneg hh (smoothTransition.nonneg _))),
    by linarith only [mul_le_of_le_one_right hh (smoothTransition.le_one (2*(r-1)/δ^3))]⟩

theorem A_pos (r : ℝ) : 0 < A δ γ r := h.pos.trans_le (h.A_bounds r).1

theorem A_mono : Monotone (A δ γ) := by
  intro r s hrs
  unfold A
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (smoothTransition.monotone (div_le_div_of_nonneg_right
      (by linarith) (pow_nonneg h.range.1.le 3))) (sub_nonneg.mpr h.lapse.2))

theorem U_nonneg (hr : 0 ≤ r) : 0 ≤ U δ γ r :=
  div_nonneg (mul_nonneg hr h.A_mono.deriv_nonneg) (h.A_pos r).le

theorem Z_bounds (hr : 1 ≤ r) : ε ≤ Z δ γ ε r ∧ Z δ γ ε r ≤ A δ γ r := by
  have ha (s : ℝ) (hs : 1 ≤ s) :
      HasDerivAt (fun x => ε+J δ γ x) (2*s*A δ γ s) s :=
    (dquad (smooth_J' δ γ) (zero_lt_one.trans_le hs)).const_add ε
  have hu : MonotoneOn (fun s => ε+J δ γ s - s^2*ε) (Ici 1) := by
    apply Transfer.mono_of_deriv (convex_Ici _)
    intro s hs
    refine ⟨_,(ha s hs).fun_sub (((hasDerivAt_id' s).fun_pow 2).mul_const ε),?_⟩
    norm_num
    linarith only [mul_le_mul_of_nonneg_left (h.A_bounds s).1 (zero_le_one.trans hs)]
  have hv : MonotoneOn (fun s => s^2*A δ γ s - (ε+J δ γ s)) (Ici 1) := by
    apply Transfer.mono_of_deriv (convex_Ici _)
    intro s hs
    refine ⟨_,(((hasDerivAt_id' s).fun_pow 2).fun_mul (dA δ γ s)).fun_sub (ha s hs),?_⟩
    norm_num
    linarith only [mul_nonneg (sq_nonneg s) (h.A_mono.deriv_nonneg (x := s))]
  have hh := hu (mem_Ici.mpr le_rfl) hr hr
  have hj := hv (mem_Ici.mpr le_rfl) hr hr
  have hz : J δ γ 1 = 0 := by simp [J,quad]
  dsimp only at hh hj
  rw [hz] at hh hj
  have hp := sq_pos_of_pos (zero_lt_one.trans_le hr)
  rw [Z,le_div_iff₀ hp,div_le_iff₀ hp]
  exact ⟨by linarith only [hh],by linarith only [hj,(h.A_bounds 1).1]⟩

theorem Z_upper (hr : 1 ≤ r) : Z δ γ ε r ≤ ε + 2*(r-1) := by
  have ha : AntitoneOn (fun s => Z δ γ ε s - 2*s) (Ici 1) := by
    apply Transfer.anti_of_deriv (convex_Ici _)
    intro s hs
    have hp := zero_lt_one.trans_le (mem_Ici.mp hs)
    refine ⟨_,(dZ δ γ ε hp).fun_sub ((hasDerivAt_id' s).const_mul 2),?_⟩
    rw [mul_one,sub_nonpos,div_le_iff₀ hp]
    linarith only [(h.A_bounds s).2,(h.Z_bounds hs).1,h.pos,mem_Ici.mp hs]
  have hh := ha (mem_Ici.mpr le_rfl) hr hr
  dsimp only at hh
  rw [Z_left] at hh
  linarith only [hh]

omit h in
theorem dproduct (hr : 1 ≤ r) : HasDerivAt (fun s => s*F δ γ ε s)
    (A δ γ r*Z δ γ ε r) r := by
  have hp := zero_lt_one.trans_le hr
  refine ((hasDerivAt_id' r).fun_mul (dF δ γ ε hp)).congr_deriv ?_
  field_simp
  ring

theorem F_pos (hr : 1 < r) : 0 < F δ γ ε r := by
  have hm : StrictMonoOn (fun s => s*F δ γ ε s) (Ici 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
      (fun s hs => (dproduct (δ := δ) (γ := γ) (ε := ε) hs).continuousAt.continuousWithinAt)
    intro s hs
    have hh := interior_subset hs
    rw [(dproduct (δ := δ) (γ := γ) (ε := ε) hh).deriv]
    exact mul_pos (h.A_pos _) (h.pos.trans_le (h.Z_bounds hh).1)
  have he := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hr.le) hr
  dsimp only at he
  rw [F_left,mul_zero] at he
  exact pos_of_mul_pos_right he (zero_le_one.trans hr.le)

theorem F_upper (hr : r ∈ Icc 1 (join δ)) : F δ γ ε r ≤ 3*δ*δ^3 := by
  have hd := h.range.1
  have hm : AntitoneOn (fun s => s*F δ γ ε s - 3*δ*(s-1)) (Icc 1 (join δ)) := by
    apply Transfer.anti_of_deriv (convex_Icc _ _)
    intro s hs
    have hu := h.pos.trans_le (h.Z_bounds hs.1).1
    refine ⟨_,(dproduct (δ := δ) (γ := γ) (ε := ε) hs.1).fun_sub
      (((hasDerivAt_id' s).sub_const 1).const_mul (3*δ)),?_⟩
    have ht : s ≤ 1+δ^3 := hs.2
    linarith only [mul_le_of_le_one_left hu.le (h.A_bounds s).2,h.Z_upper hs.1,ht,
      h.temp_bounds.2.2,cube_small h.range,hd]
  have he := hm (left_mem_Icc.mpr (hr.1.trans hr.2)) hr hr.1
  dsimp only at he
  rw [F_left] at he
  have ht : r ≤ 1+δ^3 := hr.2
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le hr.1)
  linarith only [he, mul_le_mul_of_nonneg_left ht hd.le,
    le_mul_of_one_le_left (show 0 ≤ δ*δ^3 by positivity) hr.1]

end LayerData

end HawkingRadiation.Freedom
