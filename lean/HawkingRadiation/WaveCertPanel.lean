import HawkingRadiation.WaveCertPhase

/-! # Single-panel verification in either direction of transfer -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

/-- The panel coordinate y always increases. For h positive a panel advances
the column away from the horizon. For h negative it brings in the row from
large radii. A jump to a rounded endpoint is charged separately. -/
structure Panel (g : ℝ → ℝ) (t k r₀ h : ℝ) (a b : Vec) (ε : ℝ) : Prop where
  start : 1 < r₀
  finish : 1 < r₀+h
  trial : ∃ U : ℝ → Vec, U 0 = a ∧ U 1 = b ∧ ContinuousOn U (Icc 0 1) ∧
    ∀ y ∈ Ioo (0:ℝ) 1, ∃ e, N e ≤ ε ∧
      HasDerivAt U ((h*(t*k)/g (t*(r₀+h*y))) • J (U y) -
        (2*|h|/(r₀+h*y)) • D (U y) + e) y

variable {g : ℝ → ℝ} {k t r₀ h ε δ : ℝ} {a b : Vec} {P Q : Solution g k (Ioi t)}

theorem Panel.radius (p : Panel g t k r₀ h a b ε) {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) :
    1 < r₀+h*y := by
  rcases le_total 0 h with hh|hh
  · exact p.start.trans_le (le_add_of_nonneg_right (mul_nonneg hh hy.1))
  · exact p.finish.trans_le (add_le_add_right
      (by simpa only [mul_one] using mul_le_mul_of_nonpos_left hy.2 hh) _)

theorem constant_phase (ρ δ : ℝ) (u v : Vec) (z : ℂ) :
    z • (ρ • J u - δ • D u) - (ρ • J v - δ • D v) =
      ρ • J (z • u - v) - δ • D (z • u - v) := by
  ext1 <;> simp only [J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    smul_eq_mul,Complex.real_smul] <;> ring

theorem Panel.close (p : Panel g t k r₀ h a b ε) {X : ℝ → Vec}
    (hd : ∀ y ∈ Icc (0:ℝ) 1, HasDerivAt X ((h*(t*k)/g (t*(r₀+h*y))) • J (X y) -
        (2*|h|/(r₀+h*y)) • D (X y)) y)
    (ha : Close (X 0) a δ) : Close (X 1) b (δ+ε) := by
  obtain ⟨z,hz,hz'⟩ := ha
  obtain ⟨U,h₀,h₁,hc,hU⟩ := p.trial
  have hx : ContinuousOn X (Icc 0 1) := fun y hy => (hd y hy).continuousAt.continuousWithinAt
  have hh : N (z • X 1 - U 1) ≤ N (z • X 0 - U 0) + (ε*1 - ε*0) := by
    refine residual_forward (v := fun y => z • X y - U y) (E := fun y => ε*y) zero_le_one
      (((continuousOn_const (c := z)).smul hx).sub hc)
      ((continuousOn_const (c := ε)).mul continuousOn_id) ?_
    intro y hy
    have hr := zero_lt_one.trans (p.radius (Ioo_subset_Icc_self hy))
    obtain ⟨e,he,hv⟩ := hU y hy
    refine ⟨h*(t*k)/g (t*(r₀+h*y)),-(2*|h|/(r₀+h*y)),0,-e,ε,?_,?_,?_,by rwa [N_neg]⟩
    · have h' := ((hd y (Ioo_subset_Icc_self hy)).const_smul z).sub hv
      rw [← sub_sub,constant_phase] at h'
      simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero,neg_smul,← sub_eq_add_neg]
      exact h'
    · simpa only [mul_one] using (hasDerivAt_id' y).const_mul ε
    · exact neg_nonpos.mpr (by positivity)
  rw [h₀,h₁,mul_one,mul_zero,sub_zero] at hh
  exact ⟨z,hz,hh.trans (add_le_add_left hz' _)⟩

theorem col_panel_deriv (Q : Solution g k (Ioi t)) (ht : 0 < t)
    (hh : 0 ≤ h) {y : ℝ} (hr : 1 < r₀+h*y) :
    HasDerivAt (fun x => col Q (r₀+h*x))
      ((h*(t*k)/g (t*(r₀+h*y))) • J (col Q (r₀+h*y)) -
        (2*|h|/(r₀+h*y)) • D (col Q (r₀+h*y))) y := by
  have hc : HasDerivAt (fun x => r₀+h*x) h y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul h).const_add r₀
  refine ((col_deriv Q ht hr).scomp y hc).congr_deriv ?_
  rw [smul_sub,smul_smul,smul_smul,abs_of_nonneg hh,← mul_div_assoc,← mul_div_assoc,mul_comm h 2]

theorem row_panel_deriv (P : Solution g k (Ioi t)) (ht : 0 < t)
    (hh : h ≤ 0) {y : ℝ} (hr : 1 < r₀+h*y) :
    HasDerivAt (fun x => row P (r₀+h*x))
      ((h*(t*k)/g (t*(r₀+h*y))) • J (row P (r₀+h*y)) -
        (2*|h|/(r₀+h*y)) • D (row P (r₀+h*y))) y := by
  have hc : HasDerivAt (fun x => r₀+h*x) h y := by
    simpa only [mul_one] using ((hasDerivAt_id' y).const_mul h).const_add r₀
  refine ((row_deriv P ht hr).scomp y hc).congr_deriv ?_
  rw [smul_add,smul_smul,smul_smul,abs_of_nonpos hh,
    ← mul_div_assoc,← mul_div_assoc,mul_comm h 2,mul_neg,neg_div,neg_smul,sub_neg_eq_add]

theorem Panel.col_close (p : Panel g t k r₀ h a b ε) (ht : 0 < t) (hh : 0 ≤ h)
    (ha : Close (col Q r₀) a δ) : Close (col Q (r₀+h)) b (δ+ε) := by
  have hd := p.close (δ := δ) (X := fun x => col Q (r₀+h*x))
    (fun _ hx => col_panel_deriv Q ht hh (p.radius hx))
  simpa only [mul_one] using hd (by simpa only [mul_zero,add_zero] using ha)

theorem Panel.row_close (p : Panel g t k r₀ h a b ε) (ht : 0 < t) (hh : h ≤ 0)
    (ha : Close (row P r₀) a δ) : Close (row P (r₀+h)) b (δ+ε) := by
  have hd := p.close (δ := δ) (X := fun x => row P (r₀+h*x))
    (fun _ hx => row_panel_deriv P ht hh (p.radius hx))
  simpa only [mul_one] using hd (by simpa only [mul_zero,add_zero] using ha)

theorem Close.round (ha : Close a b δ) {c : Vec} (hb : N (b-c) ≤ ε) :
    Close a c (δ+ε) := ha.trans (close_of_bound hb)

end HawkingRadiation.WaveCert
