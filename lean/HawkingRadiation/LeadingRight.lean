import HawkingRadiation.LeadingJoin

/-!
# Removing finite right leads by Wronskian estimates

The common truncation sequence works for each positive energy. Existence
of a global decaying model or a model spectral measure is unnecessary.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat
open HawkingRadiation.Uniform.Weyl (Segment)

variable {a d b c r x : ℝ} {w v u q U Q : ℝ → ℝ} {G : ℝ → ℝ → ℝ}

private theorem finite_wronskian (h : Lead d b w u q x) (hU : Lead d c w U Q x)
    (hbc : b ≤ c) : U d - u d = U b * q b - u b * Q b := by
  let W := fun r => U r*q r - u r*Q r
  have hc : ContinuousOn W (Icc d b) :=
    ((hU.cU.mono (Icc_subset_Icc_right hbc)).mul h.cQ).sub
      (h.cU.mul (hU.cQ.mono (Icc_subset_Icc_right hbc)))
  have hd (r : ℝ) (hr : r ∈ Ioo d b) : HasDerivAt W 0 r := by
    have hu := Ioo_subset_Ioo_right hbc hr
    apply (((hU.dU r hu).fun_mul (h.dQ r hr)).fun_sub
      ((h.dU r hr).fun_mul (hU.dQ r hu))).congr_deriv
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h.order hc
    (f' := fun _ => 0) hd intervalIntegrable_const
  simpa only [W,h.start,hU.start,mul_one] using (sub_eq_zero.mp
    (show W b - W d = 0 by simpa using he.symm)).symm

theorem finite_unique (h : Lead d b w u q x) (hU : Lead d b w U Q x) : U d = u d := by
  have he := finite_wronskian h hU le_rfl
  rw [h.terminal,hU.terminal] at he
  linarith only [he]

private theorem finite_gap (h : Lead d b w u q x) (hU : Lead d c w U Q x)
    (hbc : b ≤ c) : dist (u d) (U d) ≤ 2/(sqrt x*b^2) := by
  have hu := right_mem_Icc.mpr h.order
  have hv : b ∈ Icc d c := ⟨h.order,hbc⟩
  have h₁ := (le_div_self (hU.field_pos hv).le (hU.flux_pos hv)
    (hU.flux_le hv)).trans (hU.diagonal_le hv)
  have h₂ := (le_div_self (h.field_pos hu).le (h.flux_pos hu)
    (h.flux_le hu)).trans (h.diagonal_le hu)
  rw [dist_comm,Real.dist_eq,finite_wronskian h hU hbc]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_pos (mul_pos (hU.field_pos hv) (h.flux_pos hu)),
    abs_of_pos (mul_pos (h.field_pos hu) (hU.flux_pos hv))]
  have h₃ := (mul_le_of_le_one_right (hU.field_pos hv).le (h.flux_le hu)).trans h₁
  have h₄ := (mul_le_of_le_one_right (h.field_pos hu).le (hU.flux_le hv)).trans h₂
  exact (add_le_add h₃ h₄).trans_eq (by ring)

variable {B : ℕ → ℝ} {V P : ℕ → ℝ → ℝ → ℝ}

theorem finite_limit (hb : Tendsto B atTop atTop) (hm : Monotone B)
    (h : ∀ n, Family d (B n) w (V n) (P n)) :
    ∃ M : ℝ → ℝ, ∀ y, 0 < y → Tendsto (fun n => V n d y) atTop (𝓝 (M y)) := by
  have hex (y : ℝ) : ∃ m : ℝ, 0 < y → Tendsto (fun n => V n d y) atTop (𝓝 m) := by
    by_cases hy : 0 < y
    · have h₁ := (tendsto_const_nhds (x := (2:ℝ))).div_atTop
        (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hb).const_mul_atTop (sqrt_pos.mpr hy))
      have hc : CauchySeq (fun n => V n d y) := cauchySeq_of_le_tendsto_0' _
        (fun n m hnm => finite_gap (u := fun r => V n r y) (U := fun r => V m r y)
          (h n y hy) (h m y hy) (hm hnm)) h₁
      obtain ⟨m,ht⟩ := cauchySeq_tendsto_of_complete hc
      exact ⟨m,fun _ => ht⟩
    exact ⟨0,fun h => (hy h).elim⟩
  choose M hM using hex
  exact ⟨M,hM⟩

theorem right_trace (hd : a ≤ d) (hu : Decaying a v U Q x)
    (hb : Tendsto B atTop atTop) (h : ∀ n, Family d (B n) v (V n) (P n)) :
    Tendsto (fun n => U d - V n d x * Q d) atTop (𝓝 0) := by
  have he (n : ℕ) : U d - V n d x * Q d =
      U (B n)*P n (B n) x - V n (B n) x * Q (B n) := by
    have hl := h n x hu.energy
    let W := fun z => U z * P n z x - V n z x * Q z
    have hs : Icc d (B n) ⊆ Ici a := fun _ hz => hd.trans hz.1
    have hc : ContinuousOn W (Icc d (B n)) :=
      ((hu.cU.mono hs).mul hl.cQ).sub (hl.cU.mul (hu.cQ.mono hs))
    have ht (r : ℝ) (hr : r ∈ Ioo d (B n)) : HasDerivAt W 0 r := by
      have hh := hd.trans_lt hr.1
      apply (((hu.dU r hh).fun_mul (hl.dQ r hr)).fun_sub
        ((hl.dU r hr).fun_mul (hu.dQ r hh))).congr_deriv
      ring
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hl.order hc
      (f' := fun _ => 0) ht intervalIntegrable_const
    simpa only [W,show P n d x = 1 from hl.start,mul_one] using (sub_eq_zero.mp
      (show W (B n) - W d = 0 by simpa using he.symm)).symm
  have ht := ((hu.decay.comp hb).abs).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop
      (((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp hb).const_mul_atTop (sqrt_pos.mpr hu.energy)))
  rw [abs_zero,zero_add] at ht
  apply squeeze_zero_norm (fun n => ?_) ht
  have hl := h n x hu.energy
  have hr := right_mem_Icc.mpr hl.order
  have hf : 0 < V n (B n) x := hl.field_pos hr
  have hq : 0 < P n (B n) x := hl.flux_pos hr
  rw [Real.norm_eq_abs,he]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hf,abs_of_pos hq]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (hl.flux_le hr))
    ((mul_le_of_le_one_right hf.le (hu.flux_le (hd.trans hl.order))).trans
      ((le_div_self hf.le hq (hl.flux_le hr)).trans (hl.diagonal_le hr)))

theorem joined_true_limit (s : Segment a d v) (hg : TrueDiagonal a v G)
    (hb : Tendsto B atTop atTop) (h : ∀ n, Family d (B n) v (V n) (P n)) (hx : 0 < x) :
    Tendsto (fun n => joined a d v (V n d) x) atTop (𝓝 (G d x)) := by
  obtain ⟨U,Q,hU,_,he⟩ := hg d s.order x hx
  have hd := right_mem_Icc.mpr s.order
  have ht := (right_trace s.order hU hb h).abs.const_mul (phi a v d x)
  rw [abs_zero,mul_zero] at ht
  have hp := phi_positive s hd hx
  have hs := left_right s hU hd
  have hl := (load_bernstein s hd).1 x hx
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) ht
  have hv : 0 < V n d x := (h n x hx).field_pos (left_mem_Icc.mpr (h n x hx).order)
  have hc : 1 ≤ 1 + load a v d x * V n d x := le_add_of_nonneg_right (mul_nonneg hl hv.le)
  have h₀ : 0 < 1 + load a v d x * V n d x := zero_lt_one.trans_le hc
  have h₁ : load a v d x * phi a v d x = flux a v d x := div_mul_cancel₀ _ hp.ne'
  have hu : G d x - joined a d v (V n d) x =
      phi a v d x * (U d - V n d x * Q d) / (1 + load a v d x * V n d x) := by
    rw [← he,joined]
    field_simp
    linear_combination V n d x * hs + U d * V n d x * h₁
  rw [dist_comm,Real.dist_eq,hu,abs_div,abs_mul,abs_of_pos hp,abs_of_pos h₀]
  exact div_le_self (by positivity) hc

end HawkingRadiation.Leading
