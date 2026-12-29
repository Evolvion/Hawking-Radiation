import HawkingRadiation.GaussianDifferences

/-! Spectral signs of the inward Riccati flow by a triangular finite-difference
argument. The zero-order barriers are separated from the higher orders. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Set Real

lemma barrier {a b : ℝ} {f g : ℝ → ℝ} (hc : ContinuousOn f (Icc a b))
    (hf : 0 ≤ f a) (hd : ∀ x ∈ Ioo a b, HasDerivAt f (g x) x)
    (hg : ∀ x ∈ Ioo a b, f x < 0 → 0 ≤ g x) {r : ℝ} (hr : r ∈ Icc a b) :
    0 ≤ f r := by
  by_contra! hn
  have hs : Icc a r ⊆ Icc a b := Icc_subset_Icc_right hr.2
  have ht := isCompact_Icc.of_isClosed_subset
    ((hc.mono hs).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := 0)))
    inter_subset_left
  obtain ⟨z,⟨hz,hfz⟩,hmax⟩ := ht.exists_isGreatest ⟨a,left_mem_Icc.mpr hr.1,hf⟩
  have hm : MonotoneOn f (Icc z r) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (hc.mono (Icc_subset_Icc hz.1 hr.2)) (f' := g) ?_ ?_
    · rw [interior_Icc]
      exact fun x hx => (hd x ⟨hz.1.trans_lt hx.1,hx.2.trans_le hr.2⟩).hasDerivWithinAt
    · rw [interior_Icc]
      intro x hx
      apply hg x ⟨hz.1.trans_lt hx.1,hx.2.trans_le hr.2⟩
      exact lt_of_not_ge (fun h => hx.1.not_ge
        (hmax (show x ∈ Icc a r ∩ f ⁻¹' Ici 0 from ⟨⟨hz.1.trans hx.1.le,hx.2.le⟩,h⟩)))
  exact hn.not_ge ((show 0 ≤ f z from hfz).trans
    (hm (left_mem_Icc.mpr hz.2) (right_mem_Icc.mpr hz.2) hz.2))

/-- The independent variable increases in the inward direction. The spectral
parameter is λ=σ². In radial coordinates β is the reciprocal radius. -/
structure Inward (a b : ℝ) where
  β : ℝ → ℝ
  v : ℝ → ℝ
  l : ℝ → ℝ → ℝ
  rates : ∀ R ∈ Ioo a b, 0 ≤ β R ∧ 0 ≤ v R
  start : ∀ x > 0, l x a = 0
  cont : ∀ x > 0, ContinuousOn (l x) (Icc a b)
  range : ∀ x > 0, ∀ R ∈ Icc a b, l x R ∈ Ico 0 1
  flow : ∀ x > 0, ∀ R ∈ Ioo a b,
    HasDerivAt (l x) (β R*(1-l x R^2)-2*√x*v R*l x R) R

namespace Inward
variable {a b : ℝ} (p : Inward a b)

def u (x R : ℝ) := (1-p.l x R)/(1+p.l x R)
def m (x R : ℝ) := √x*p.u x R
def Z (x R : ℝ) := 1-p.u x R^2

lemma u_range {x R : ℝ} (hx : 0 < x) (hr : R ∈ Icc a b) :
    p.u x R ∈ Ioc 0 1 := by
  obtain ⟨hl,hu⟩ := p.range x hx R hr
  exact ⟨div_pos (sub_pos.mpr hu) (by linarith),
    (div_le_one (by linarith : 0 < 1+p.l x R)).mpr (by linarith)⟩

lemma Z_range {x R : ℝ} (hx : 0 < x) (hr : R ∈ Icc a b) :
    p.Z x R ∈ Ico 0 1 := by
  obtain ⟨hl,hu⟩ := p.u_range hx hr
  unfold Z
  constructor <;> nlinarith

lemma u_cont {x : ℝ} (hx : 0 < x) : ContinuousOn (p.u x) (Icc a b) := by
  have hc := p.cont x hx
  exact (continuousOn_const.sub hc).div (continuousOn_const.add hc)
    (fun R hr => (by linarith [(p.range x hx R hr).1] : 1+p.l x R ≠ 0))

lemma u_deriv {x R : ℝ} (hx : 0 < x) (hr : R ∈ Ioo a b) :
    HasDerivAt (p.u x) (p.v R*√x*(1-p.u x R^2)-2*p.β R*p.u x R) R := by
  have hl := (p.range x hx R (Ioo_subset_Icc_self hr)).1
  have hd := p.flow x hx R hr
  have hn : 0 < 1+p.l x R := by linarith
  refine ((hd.const_sub 1).fun_div (hd.const_add 1) hn.ne').congr_deriv ?_
  unfold u
  field_simp
  ring

lemma m_deriv {x R : ℝ} (hx : 0 < x) (hr : R ∈ Ioo a b) :
    HasDerivAt (p.m x) (p.v R*(x-p.m x R*p.m x R)-2*p.β R*p.m x R) R := by
  refine ((p.u_deriv hx hr).const_mul (√x)).congr_deriv ?_
  unfold m
  linear_combination p.v R * (Real.sq_sqrt hx.le)

lemma Z_deriv {x R : ℝ} (hx : 0 < x) (hr : R ∈ Ioo a b) :
    HasDerivAt (p.Z x)
      (4*p.β R*(1-p.Z x R)-2*p.v R*(p.m x R*p.Z x R)) R := by
  refine (((p.u_deriv hx hr).fun_pow 2).const_sub 1).congr_deriv ?_
  unfold Z m
  norm_num
  ring

lemma m_diff {x d : ℝ} (hx : 0 < x) (hd : 0 < d) (n i : ℕ) {R : ℝ} (hr : R ∈ Icc a b) :
    diff (fun j => p.m (grid x d j) R) (n+1) i ≤ 0 := by
  induction n using Nat.strong_induction_on generalizing R i with
  | h n ih =>
    let f (j : ℕ) := p.m (grid x d j)
    let g (j : ℕ) (r : ℝ) := p.v r*(grid x d j-f j r*f j r)-2*p.β r*f j r
    have hc (j : ℕ) : ContinuousOn (f j) (Icc a b) :=
      continuousOn_const.mul (p.u_cont (grid_pos hx hd j))
    have hg (j : ℕ) (r : ℝ) (h : r ∈ Ioo a b) : HasDerivAt (f j) (g j r) r :=
      p.m_deriv (grid_pos hx hd j) h
    apply neg_nonneg.mp
    refine barrier (g := fun r => -diff (fun j => g j r) (n+1) i)
      (diff_cont hc (n+1) i).neg ?_ (fun r h => (diff_deriv
        (f := f) (g := fun j => g j r) (fun j => hg j r h) (n+1) i).neg) ?_ hr
    · have h₀ (j : ℕ) : f j a = √(grid x d j) := by simp [f,m,u,p.start _ (grid_pos hx hd j)]
      simp only [Pi.neg_apply,h₀,neg_nonneg]
      exact grid_sqrt_diff hx hd n i
    · intro r h hn
      simp only [Pi.neg_apply,neg_lt_zero] at hn
      have hfr (j : ℕ) : 0 < f j r := mul_pos (sqrt_pos.mpr (grid_pos hx hd j))
        (p.u_range (grid_pos hx hd j) (Ioo_subset_Icc_self h)).1
      have hs := diff_square_strict hfr
        (fun j hj k => ih j hj k (Ioo_subset_Icc_self h)) hn
      obtain ⟨hβ,hv⟩ := p.rates r h
      rw [neg_nonneg]
      unfold g
      rw [diff_sub,diff_scale,diff_scale,diff_sub]
      exact sub_nonpos.mpr (le_trans
        (mul_nonpos_of_nonneg_of_nonpos hv (sub_nonpos.mpr ((grid_diff hd n i).trans hs.le)))
        (mul_nonneg (by positivity) hn.le))

theorem Z_diff {R : ℝ} (hr : R ∈ Icc a b) :
    DifferencePositive (fun x => p.Z x R) := by
  intro x d hx hd n i
  induction n using Nat.strong_induction_on generalizing R i with
  | h n ih =>
    cases n with
    | zero => exact (p.Z_range (grid_pos hx hd i) hr).1
    | succ n =>
      let f (j : ℕ) := p.Z (grid x d j)
      let g (j : ℕ) (r : ℝ) :=
        4*p.β r*(1-f j r) - 2*p.v r*(p.m (grid x d j) r*f j r)
      have hc (j : ℕ) : ContinuousOn (f j) (Icc a b) :=
        continuousOn_const.sub ((p.u_cont (grid_pos hx hd j)).pow 2)
      have hg (j : ℕ) (r : ℝ) (h : r ∈ Ioo a b) : HasDerivAt (f j) (g j r) r :=
        p.Z_deriv (grid_pos hx hd j) h
      refine barrier (g := fun r => diff (fun j => g j r) (n+1) i)
        (diff_cont hc (n+1) i) ?_ (fun r h => diff_deriv
          (f := f) (g := fun j => g j r) (fun j => hg j r h) (n+1) i) ?_ hr
      · have h₀ (j : ℕ) : f j a = 0 := by simp [f,Z,u,p.start _ (grid_pos hx hd j)]
        simp only [h₀,diff_const,le_refl]
      · intro r h hn
        have h' := Ioo_subset_Icc_self h
        have hs : diff (fun j => p.m (grid x d j) r*f j r) (n+1) i ≤ 0 := by
          refine diff_product_neg (f := fun j => p.m (grid x d j) r)
            (g := fun j => f j r) ?_
          intro j l hj
          cases j with
          | zero =>
            rw [zero_add] at hj
            subst l
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sqrt_nonneg _)
              (p.u_range (grid_pos hx hd i) h').1.le) hn.le
          | succ j =>
            exact mul_nonpos_of_nonpos_of_nonneg (p.m_diff hx hd j i h')
              (ih l (by omega) h' _)
        obtain ⟨hβ,hv⟩ := p.rates r h
        unfold g
        rw [diff_sub,diff_scale,diff_scale,diff_sub,diff_const]
        exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hs)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hn.le)))

end Inward
end HawkingRadiation.Uniform
