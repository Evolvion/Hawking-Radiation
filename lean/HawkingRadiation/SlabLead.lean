import HawkingRadiation.HeatLeadLimit

/-!
# Uniform resolvent gain on a finite lead

Three Laplace tests will suffice for strict Planck comparison. We bound
the normalized resolvent at a low and a high energy. The argument works
for any slowness in [1,3], with estimates independent of the left wall
and of the truncation radius beyond 8B.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {a b x B r : ℝ} {v u q : ℝ → ℝ}

def low (B : ℝ) : ℝ := (1 / (100 * B)) ^ 2
def high (B : ℝ) : ℝ := (1024 / B) ^ 2

theorem low_pos (hB : 0 < B) : 0 < low B := by unfold low; positivity
theorem high_pos (hB : 0 < B) : 0 < high B := by unfold high; positivity

theorem flux_anti (h : Lead a b v u q x) : AntitoneOn q (Icc a b) := by
  apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) h.cQ
  · rw [interior_Icc]
    exact fun _ hr => (h.dQ _ hr).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(h.dQ _ hr).deriv]
    have hx := h.energy
    have hu := h.field_pos (Ioo_subset_Icc_self hr)
    have hv := h.speed r hr
    exact neg_nonpos.mpr (by positivity)

theorem low_flux (hB : 0 < B) (h : Lead a b v u q (low B))
    (hv : ∀ s ∈ Icc a b, v s ≤ 3) (ha : a ≤ B / 2) (hb : 8 * B ≤ b)
    (hr : r ∈ Icc B (2 * B)) : 3 / 4 ≤ q r := by
  let c := 3 * sqrt (low B)
  have hc : c = 3 / (100 * B) := by
    rw [show c = 3 * sqrt (low B) from rfl, low, sqrt_sq (by positivity)]
    ring
  have hm : MonotoneOn (fun s => q s + c * s) (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      (h.cQ.add (continuousOn_const.mul continuousOn_id))
    · rw [interior_Icc]
      exact fun _ hs => ((h.flux_ode hs).fun_add
        ((hasDerivAt_id' _).const_mul c)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      change 0 ≤ deriv (fun s => q s + c * s) s
      rw [((h.flux_ode hs).fun_add ((hasDerivAt_id' _).const_mul c)).deriv]
      have hs' := Ioo_subset_Icc_self hs
      have h₁ := mul_le_mul (hv s hs') (h.admittance_le hs') (h.admittance_pos hs').le
        (by norm_num)
      have h₂ := mul_le_of_le_one_right
        (mul_nonneg (h.speed s hs) (h.admittance_pos hs').le) (h.flux_le hs')
      unfold c
      linarith
  have hr' : r ∈ Icc a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have he := hm (left_mem_Icc.mpr h.order) hr' hr'.1
  dsimp only at he
  rw [h.start, hc] at he
  have h₀ := h.left
  have h₁ := mul_le_mul_of_nonneg_left hr.2 (by positivity : 0 ≤ 3 / (100 * B))
  rw [show 3 / (100 * B) * (2 * B) = 3 / 50 by field_simp; norm_num] at h₁
  linarith [mul_nonneg (by positivity : 0 ≤ 3 / (100 * B)) h₀.le]

theorem low_field (hB : 0 < B) (h : Lead a b v u q (low B))
    (hv : ∀ s ∈ Icc a b, v s ≤ 3) (ha : a ≤ B / 2) (hb : 8 * B ≤ b)
    (hr : r ∈ Icc B (2 * B)) : sqrt (low B) * r ^ 2 * u r ≤ 1 / 4 := by
  have hm : MonotoneOn (fun s => u s - 3 / s) (Icc a b) := by
    have hc : ContinuousOn (fun s => (3:ℝ) / s) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun _ hs => (h.radius hs).ne')
    have hd {s : ℝ} (hs : s ∈ Ioo a b) := (h.dU s hs).fun_sub
      ((hasDerivAt_const s 3).fun_div (hasDerivAt_id' s)
        (h.radius (Ioo_subset_Icc_self hs)).ne')
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (h.cU.sub hc)
    · rw [interior_Icc]
      exact fun _ hs => (hd hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      change 0 ≤ deriv (fun s => u s - 3 / s) s
      rw [(hd hs).deriv]
      have hs' := Ioo_subset_Icc_self hs
      have hs₀ := h.radius hs'
      have h₁ := mul_le_of_le_one_right (h.speed s hs) (h.flux_le hs')
      field_simp
      linarith [hv s hs']
  have hr' : r ∈ Icc a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hc : 8 * B ∈ Icc a b := ⟨by linarith, hb⟩
  have hs : sqrt (low B) = 1 / (100 * B) := by unfold low; rw [sqrt_sq (by positivity)]
  have he := hm hr' hc (by linarith [hr.2])
  dsimp only at he
  have hu : u (8 * B) ≤ 1 / (sqrt (low B) * (8 * B) ^ 2) :=
    (div_le_iff₀ (h.flux_pos hc)).mp (h.diagonal_le hc) |>.trans
      (mul_le_of_le_one_right (by positivity) (h.flux_le hc))
  rw [hs] at hu ⊢
  have h₁ : 3 / r ≤ 3 / B := div_le_div_of_nonneg_left (by norm_num) hB hr.1
  have h₂ : u r ≤ 5 / B := by
    have h₃ : 1 / (1 / (100 * B) * (8 * B) ^ 2) = 25 / (16 * B) := by
      field_simp
      norm_num
    rw [h₃] at hu
    have h₄ : 25 / (16 * B) + 3 / B ≤ 5 / B := by field_simp; norm_num
    linarith [show 0 ≤ 3 / (8 * B) by positivity]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (h.radius hr').le hr.2 2) (by positivity)) h₂
    (h.field_pos hr').le (by positivity)).trans ?_
  field_simp
  norm_num

theorem high_flux (hB : 0 < B) (h : Lead a b v u q (high B))
    (hv : ∀ s ∈ Icc a b, 1 ≤ v s) (ha : a ≤ B / 2) (hb : 8 * B ≤ b)
    (hr : r ∈ Icc B (2 * B)) : q r ≤ 1 / 128 := by
  have h₀ : B / 2 ∈ Icc a b := ⟨ha, by linarith⟩
  have h₁ : B ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h₂ : Icc (B/2) B ⊆ Icc a b := Icc_subset_Icc ha h₁.2
  have hm : AntitoneOn (fun s => u s - q B / s) (Icc (B/2) B) := by
    have hc : ContinuousOn (fun s => q B / s) (Icc (B/2) B) :=
      continuousOn_const.div continuousOn_id (fun _ hs => (h.radius (h₂ hs)).ne')
    have hd {s : ℝ} (hs : s ∈ Ioo (B/2) B) := (h.dU s
      ⟨ha.trans_lt hs.1, hs.2.trans_le h₁.2⟩).fun_sub
        ((hasDerivAt_const s (q B)).fun_div (hasDerivAt_id' s)
          (h.radius (h₂ (Ioo_subset_Icc_self hs))).ne')
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) ((h.cU.mono h₂).sub hc)
    · rw [interior_Icc]
      exact fun _ hs => (hd hs).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      change deriv (fun s => u s - q B / s) s ≤ 0
      rw [(hd hs).deriv]
      have hs' := h₂ (Ioo_subset_Icc_self hs)
      have hs₀ := h.radius hs'
      have he := (flux_anti h hs' h₁ hs.2.le).trans (le_mul_of_one_le_left
        (h.flux_pos hs').le (hv s hs'))
      field_simp
      linarith
  have hu : u (B/2) ≤ 1 / (sqrt (high B) * (B/2) ^ 2) :=
    (div_le_iff₀ (h.flux_pos h₀)).mp (h.diagonal_le h₀) |>.trans
      (mul_le_of_le_one_right (by positivity) (h.flux_le h₀))
  have hs : sqrt (high B) = 1024 / B := by unfold high; rw [sqrt_sq (by positivity)]
  rw [hs] at hu
  have hl : B / 2 ≤ B := by linarith
  have he := hm (left_mem_Icc.mpr hl) (right_mem_Icc.mpr hl) hl
  dsimp only at he
  refine (flux_anti h h₁ ⟨by linarith [hr.1], by linarith [hr.2]⟩ hr.1).trans ?_
  have hp := h.field_pos h₁
  field_simp at he hu
  linarith [mul_pos hp hB]

end HawkingRadiation.Heat.Slab
