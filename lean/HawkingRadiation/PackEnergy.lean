import HawkingRadiation.PackField

/-! # Energy control of certified trial polynomials -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open WaveCert Set

variable {n : ℕ} {p v : Path} {P V : Field} {x y : ℝ}
  {r : Rate} {ρ δ σ : ℝ → ℝ}

theorem coarse {a : Bi} (hn : n ≤ 128) (h : Grid a n 128 limit)
    (hx : |x| ≤ 1) (hy : y ∈ Icc (0:ℝ) 1) :
    |value x y a/unit| ≤ 10^14 := by
  rw [abs_div,abs_of_pos unit_pos,div_le_iff₀ unit_pos]
  have hs := h.estimate hx (by rw [abs_of_nonneg hy.1]; exact hy.2)
  apply (hs.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Nat.cast_le (α := ℝ) |>.mpr hn) (by positivity)) (by positivity : 0 ≤ (↑(128 : ℕ) : ℝ)))).trans
  norm_num [unit,limit]

theorem Path.Rep.coarse_N (h : p.Rep n P) (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hy : y ∈ Icc (0:ℝ) 1) :
    N (P.val x y) ≤ 10^15 := by
  refine (N_components _).trans ((add_le_add
    (add_le_add (coarse hn h.a.fits hx hy) (coarse hn h.b.fits hx hy))
    (add_le_add (coarse hn h.c.fits hx hy) (coarse hn h.d.fits hx hy))).trans ?_)
  norm_num

theorem path_bound {M L : ℝ} (hn : n ≤ 128) (hp : p.Rep n P) (hu : v.Rep n V)
    (hr : r.Valid n x ρ δ σ) (ht : p.check n r v)
    (hx : |x| ≤ 1) (hd : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ δ y)
    (hM : ∀ y ∈ Ioo (0:ℝ) 1, N (V.val x y) ≤ M)
    (hL : ∀ y ∈ Ioo (0:ℝ) 1, |σ y| ≤ L) (hm : M ≤ 10^15)
    (hy : y ∈ Icc (0:ℝ) 1) :
    N (P.val x y) ≤ N (P.val x 0) + (L*M + 1) := by
  have hm₀ := (N_nonneg _).trans (hM (1/2) (by constructor <;> norm_num))
  have hl₀ := (abs_nonneg _).trans (hL (1/2) (by constructor <;> norm_num))
  let E (z : ℝ) := z*(L*M+1)
  have he : E y - E 0 ≤ L*M+1 := by
    simp only [E,zero_mul,sub_zero]
    exact mul_le_of_le_one_left (by positivity) hy.2
  refine le_trans (residual_forward (v := P.val x) hy.1 (P.cont x).continuousOn
    (show ContinuousOn E (Icc 0 y) by unfold E; fun_prop) ?_) (by gcongr)
  intro z hz
  have hs : z ∈ Ioo (0:ℝ) 1 := ⟨hz.1,hz.2.trans_le hy.2⟩
  let a := P.val x z
  let b := V.val x z
  let error := P.diff.val x z - rhs (ρ z) (δ z) (σ z) a b
  have hc : N error ≤ 1 := by
    apply (hp.error hn hu hr ht hx hs).trans
    unfold rateError
    linarith only [hp.coarse_N hn hx (Ioo_subset_Icc_self hs),hM z hs,hm]
  refine ⟨ρ z,-δ z,0,σ z • J b + error,L*M+1,(P.deriv x z).congr_deriv ?_,
    by simpa only [one_mul] using (hasDerivAt_id' z).mul_const (L*M+1),
    neg_nonpos.mpr (hd z hs),?_⟩
  · simp only [Complex.ofReal_zero,mul_zero,zero_smul,add_zero,neg_smul,error,rhs,a,b]
    abel
  apply (N_triangle ..).trans
  rw [N_smul,N_J]
  exact add_le_add (mul_le_mul (hL z hs) (hM z hs) (N_nonneg _) hl₀) hc

def stepError : ℝ := 1/10^16

theorem Path.Rep.sound (hn : n ≤ 128) (hp : p.Rep n P) (hu : v.Rep n V)
    (hr : r.Valid n x ρ δ σ) (ht : p.check n r v)
    (hx : |x| ≤ 1) (hd : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ δ y)
    (hi : N (P.val x 0) ≤ 100000)
    (hV : ∀ y ∈ Ioo (0:ℝ) 1, N (V.val x y) ≤ 100001)
    (hs : ∀ y ∈ Ioo (0:ℝ) 1, |σ y| ≤ 10)
    (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ e : Vec, N e ≤ stepError ∧ HasDerivAt (P.val x)
      (rhs (ρ y) (δ y) (σ y) (P.val x y) (V.val x y) + e) y := by
  have hc := path_bound hn hp hu hr ht hx hd hV hs (by norm_num) (Ioo_subset_Icc_self hy)
  refine ⟨_,(hp.error hn hu hr ht hx hy).trans ?_,(P.deriv x y).congr_deriv ?_⟩
  · unfold rateError stepError
    linarith only [hi,hc,hV y hy]
  abel

theorem Path.Rep.simple (hn : n ≤ 128) (hp : p.Rep n P)
    (hr : r.Valid n x ρ δ 0) (ht : p.check n r Path.zero)
    (hx : |x| ≤ 1) (hd : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ δ y)
    (hi : N (P.val x 0) ≤ 100000) (hy : y ∈ Ioo (0:ℝ) 1) :
    ∃ e : Vec, N e ≤ stepError ∧ HasDerivAt (P.val x)
      ((ρ y) • J (P.val x y) - (δ y) • D (P.val x y) + e) y := by
  simpa only [rhs,Pi.zero_apply,zero_smul,add_zero] using hp.sound hn
    (Path.zero_rep n) hr ht hx hd hi (by simp) (by simp) hy

end HawkingRadiation.Pack
