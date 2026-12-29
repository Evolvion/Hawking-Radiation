import HawkingRadiation.PrecisionGeometryResidual

/-! # From algebraic residuals to uniform errors

The same estimates apply at the fixed expansion center and at any
nearby slope. No derivatives of numerically fitted coefficients are
assumed to approximate derivatives of the stationary root.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Precision
open Support

def error (l : ℝ) : ℝ := 1/10^19 + 3*|l-center|
def T (l c : ℝ) : ℝ := K l c + l*G l c

variable {l c x y : ℝ}

theorem floor (l : ℝ) : 1/10^19 ≤ error l := le_add_of_nonneg_right (by positivity)
theorem error_pos (l : ℝ) : 0 < error l := (by norm_num : (0:ℝ) < 1/10^19).trans_le (floor l)

theorem root_error (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |X l c - root.atC c| ≤ error l := by
  let x := root.atC c
  have hx : x ∈ Icc (23/10:ℝ) (29/10) := root_mem hc
  have hp : 0 < x := by linarith [hx.1]
  have hr : |R center x c| ≤ 1/10^19 := by
    have hh := root_residual hc
    rw [abs_mul,abs_of_nonneg (sq_nonneg _)] at hh
    exact (le_mul_of_one_le_left (abs_nonneg _) (by nlinarith [hx.1] : 1 ≤ x^2)).trans hh
  have hd : |Dx x c| ≤ 20 := by
    rw [abs_of_nonneg (by linarith [Dx_lower hc hx.1] : 0 ≤ Dx x c)]
    have hh : 8*c^2/x^2 ≤ 1 := (div_le_one (sq_pos_of_pos hp)).mpr
      (by nlinarith [hx.1,pow_le_pow_left₀ hc.1 hc.2 2])
    unfold Dx
    linarith [hx.2,hc.1]
  have hv : |R l x c| ≤ 1/10^19 + 20*|l-center| := by
    rw [show R l x c = R center x c + Dx x c * (l-center) by unfold R Dx; ring]
    refine (abs_add_le _ _).trans (add_le_add hr ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)
  have he := X_mem hl hc
  have hs := slope_lower hl hc hx.1 he.1.le
  have hh := R_sub l c hp.ne' (show X l c ≠ 0 by linarith [he.1])
  rw [R_X hl hc,sub_zero] at hh
  rw [hh,abs_mul,abs_of_pos (by linarith : 0 < slope l c x (X l c))] at hv
  change |X l c-x| ≤ _
  unfold error
  linarith only [hv,mul_le_mul_of_nonneg_left hs.le (abs_nonneg (X l c-x)),abs_nonneg (l-center)]

theorem D_sensitivity (hx : x ∈ Icc (23/10:ℝ) (29/10))
    (hy : y ∈ Icc (23/10:ℝ) (29/10)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |D x c - D y c| ≤ 20*|x-y| := by
  have hx₀ : 0 < x := by linarith [hx.1]
  have hy₀ : 0 < y := by linarith [hy.1]
  have hh : 8*c^2/(x*y) ≤ 1 := (div_le_one (by positivity)).mpr (by
    linarith only [pow_le_pow_left₀ hc.1 hc.2 2,
      mul_le_mul hx.1 hy.1 (by norm_num) hx₀.le])
  have hd : |4*(x+y)-5-4*c+8*c^2/(x*y)| ≤ 20 := by
    have h₀ : 0 ≤ 8*c^2/(x*y) := by positivity
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2,hy.1,hy.2,hc.1,hc.2]
  rw [show D x c-D y c = (4*(x+y)-5-4*c+8*c^2/(x*y))*(x-y) by
    unfold D; field_simp; ring,abs_mul]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

theorem N_sensitivity (hx : x ∈ Icc (23/10:ℝ) (29/10))
    (hy : y ∈ Icc (23/10:ℝ) (29/10)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |N x c - N y c| ≤ 2*|x-y| := by
  have hx₀ : 0 < x := by linarith [hx.1]
  have hy₀ : 0 < y := by linarith [hy.1]
  have hh : 4*c/(x*y) ≤ 1 := (div_le_one (by positivity)).mpr (by
    linarith only [hc.2,mul_le_mul hx.1 hy.1 (by norm_num) hx₀.le])
  have hd : |2-4*c/(x*y)| ≤ 2 := by
    have h₀ : 0 ≤ 4*c/(x*y) := div_nonneg (mul_nonneg (by norm_num) hc.1) (by positivity)
    rw [abs_le]
    constructor <;> linarith
  rw [show N x c-N y c = (2-4*c/(x*y))*(x-y) by unfold N; field_simp; ring,abs_mul]
  exact mul_le_mul_of_nonneg_right hd (abs_nonneg _)

private theorem ratio_error (hl : l ∈ Icc (59/100:ℝ) (63/100))
    (hc : c ∈ Icc (0:ℝ) (1/4)) {p d f : ℝ} (hp : |p| ≤ 1/5)
    (hu : |d-f| ≤ 2*error l)
    (hr : |root.atC c * (p*D (root.atC c) c-f)| ≤ 1/10^19) :
    |d/D (X l c) c - p| ≤ error l := by
  have hx := X_mem hl hc
  have hD := D_X_pos hl hc
  have hb := D_lower hc hx.1.le
  have he := error_pos l
  have h₁ := (D_sensitivity (Ioo_subset_Icc_self hx) (root_mem hc) hc).trans
    (mul_le_mul_of_nonneg_left (root_error hl hc) (by norm_num))
  have h₂ : |p*(D (X l c) c-D (root.atC c) c)| ≤ 4*error l := by
    rw [abs_mul]
    exact (mul_le_mul hp h₁ (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have h₃ : |p*D (root.atC c) c-f| ≤ error l := by
    rw [abs_mul] at hr
    exact (le_mul_of_one_le_left (abs_nonneg _) (by
      linarith [(root_mem hc).1,le_abs_self (root.atC c)])).trans (hr.trans (floor l))
  rw [div_sub' hD.ne',abs_div,abs_of_pos hD,div_le_iff₀ hD,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    mul_le_mul_of_nonneg_left hb he.le,he]

theorem g_error (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |1/D (X l c) c - 8*gl.diff.atC c| ≤ error l :=
  ratio_error hl hc ((gl_bound hc).trans (by norm_num))
    (by rw [sub_self,abs_zero]; exact mul_nonneg (by norm_num) (error_pos l).le) (gl_residual hc)

theorem n_error (hl : l ∈ Icc (59/100:ℝ) (63/100)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |N (X l c) c/D (X l c) c - 8*nl.diff.atC c| ≤ error l :=
  ratio_error hl hc (nl_bound hc)
    ((N_sensitivity (Ioo_subset_Icc_self (X_mem hl hc)) (root_mem hc) hc).trans
      (mul_le_mul_of_nonneg_left (root_error hl hc) (by norm_num))) (nl_residual hc)

end HawkingRadiation.Precision
