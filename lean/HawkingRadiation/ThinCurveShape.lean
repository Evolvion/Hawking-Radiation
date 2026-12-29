import HawkingRadiation.LayerField

/-! # Exact limiting shell at five horizon radii -/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff

namespace HawkingRadiation.Thin

open HawkingRadiation.Support

/-- Interior lapse and twice the exterior mass in horizon units. -/
def alpha : ℝ := (13+2*√11)/20
def mass : ℝ := 5-16/5*alpha^2

/-- The parameter y is the interior lapse divided by the local lapse.
The limiting metric has f = (16/25)y², and H = 1-f+Q. -/
def Q (y : ℝ) : ℝ := 1-104/25*y+16/5*y^2
def H (y : ℝ) : ℝ := 2-104/25*y+64/25*y^2
def q (y : ℝ) : ℝ := Q y/(H y)^2
def h (y : ℝ) : ℝ := -104/25+128/25*y
def p (y : ℝ) : ℝ := -104/25+32/5*y
def v (y : ℝ) : ℝ := (p y*H y-2*Q y*h y)/(H y)^3

/-- The extra interval on each side gives smooth local inverses at the ends. -/
def window := Icc (0.98:ℝ) 1.01
variable {y : ℝ}

theorem alpha_bounds : alpha ∈ Ioo (0.98:ℝ) 1 := by
  have hl : 3.3 < √11 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hu : √11 < 3.5 := (sqrt_lt (by norm_num) (by norm_num)).mpr (by norm_num)
  unfold alpha
  constructor <;> linarith

theorem alpha_pos : 0 < alpha := by linarith [alpha_bounds.1]

theorem mass_pos : 0 < mass := by
  unfold mass
  nlinarith [alpha_bounds.2,alpha_pos]

theorem inside (hy : y ∈ Icc alpha 1) : y ∈ Ioo (0.98:ℝ) 1.01 :=
  ⟨alpha_bounds.1.trans_le hy.1,hy.2.trans_lt (by norm_num)⟩

theorem included : Icc alpha 1 ⊆ window := fun _ hy => Ioo_subset_Icc_self (inside hy)

theorem H_bounds (hy : y ∈ window) : H y ∈ Ioo (0.37:ℝ) 0.42 := by
  obtain ⟨hl,hu⟩ := hy
  unfold H
  constructor
  · nlinarith [sq_nonneg (y-0.98)]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem H_pos (hy : y ∈ window) : 0 < H y := by linarith [(H_bounds hy).1]

theorem Q_upper (hy : y ∈ window) : Q y ≤ 0.07 := by
  obtain ⟨hl,hu⟩ := hy
  unfold Q
  nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem v_pos (hy : y ∈ window) : 0 < v y := by
  have hh : h y ∈ Ioo (0:ℝ) 1.1 := by
    unfold h
    constructor <;> linarith [hy.1,hy.2]
  have hp : 2 < p y := by unfold p; linarith [hy.1]
  have hb := mul_lt_mul_of_pos_right hp (H_pos hy)
  have hu := mul_le_mul_of_nonneg_right (Q_upper hy) hh.1.le
  unfold v
  exact div_pos (by linarith only [hb,hu,hh.2,(H_bounds hy).1]) (pow_pos (H_pos hy) _)

theorem dH (y : ℝ) : HasDerivAt H (h y) y := by
  have hi := hasDerivAt_id' y
  refine (((hi.const_mul (104/25)).const_sub 2).fun_add
    ((hi.fun_pow 2).const_mul (64/25))).congr_deriv ?_
  unfold h
  ring

theorem dQ (y : ℝ) : HasDerivAt Q (p y) y := by
  have hi := hasDerivAt_id' y
  refine (((hi.const_mul (104/25)).const_sub 1).fun_add
    ((hi.fun_pow 2).const_mul (16/5))).congr_deriv ?_
  unfold p
  ring

theorem dq (hy : y ∈ window) : HasDerivAt q (v y) y := by
  have hh := H_pos hy
  refine ((dQ y).fun_div ((dH y).fun_pow 2) (by positivity)).congr_deriv ?_
  unfold v
  field_simp
  ring

theorem q_smooth (hy : y ∈ window) : ContDiffAt ℝ ∞ q y := by
  have hQ : ContDiff ℝ ∞ Q := by unfold Q; fun_prop
  have hH : ContDiff ℝ ∞ H := by unfold H; fun_prop
  exact hQ.contDiffAt.div (hH.contDiffAt.pow 2) (pow_ne_zero _ (H_pos hy).ne')

theorem q_mono : StrictMonoOn q window := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun _ hy => (dq hy).continuousAt.continuousWithinAt) ?_
  intro y hy
  have hy' := interior_subset hy
  rw [(dq hy').deriv]
  exact v_pos hy'

theorem Q_alpha : Q alpha = 0 := by
  have hh := sq_sqrt (show (0:ℝ) ≤ 11 by norm_num)
  unfold Q alpha
  linarith only [hh]

theorem H_alpha : H alpha = mass/5 := by
  have hh := Q_alpha
  unfold Q at hh
  unfold H mass
  linarith only [hh]

theorem q_alpha : q alpha = 0 := by rw [q,Q_alpha,zero_div]

theorem q_one : q 1 = 1/4 := by norm_num [q,H,Q]

theorem slope_H (hy : y ∈ window) : N (1/H y) (q y) = y*h y/H y := by
  have hh := H_pos hy
  unfold N q
  field_simp
  unfold H Q h
  ring

theorem slope_q (hy : y ∈ window) : D (1/H y) (q y) = y*v y := by
  have hh := H_pos hy
  unfold D q v
  field_simp
  unfold H Q h p
  ring

end HawkingRadiation.Thin
