import HawkingRadiation.ProfileCertResidual
import HawkingRadiation.FiniteLayerFamily

/-! # A stable residual argument for the flat cutoff

Write the cutoff as a logistic differential equation. Its singular
coefficient damps an error propagated from the centre toward either end.
The residual check, made after clearing the denominator, is therefore
sufficient even on the two constant strips. -/

open Real Set Filter
open scoped Topology
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

def sign (pos : Bool) : ℝ := if pos then 1 else -1

def slope (x : ℝ) := 2*(1+x^2)/(1-x^2)^2

variable {x P : ℝ}

theorem cutoff_zero : chi 0 = 1/2 := by
  rw [chi_eq (by norm_num : (0:ℝ) ∈ Ioo (-1:ℝ) 1)]; norm_num

theorem cutoff_mem (x : ℝ) : chi x ∈ Icc (0:ℝ) 1 := by
  constructor
  · rcases le_total x 1 with h|h
    · simpa only [chi_right (le_refl 1)] using chi_antitone h
    exact (chi_right h).ge
  rcases le_total x (-1) with h|h
  · exact (chi_left h).le
  simpa only [chi_left (le_refl (-1))] using chi_antitone h

private theorem cutoff_half : chi (1/2) ≤ 1/4 ∧ 3/4 ≤ chi (-1/2) := by
  have he : 3 ≤ exp (4/3) := by
    rw [show (4:ℝ)/3 = 1+1/3 by norm_num,exp_add]
    exact (by norm_num : (3:ℝ) ≤ (5/2)*(1/3+1)).trans
      (mul_le_mul (by linarith only [exp_one_gt_d9]) (add_one_le_exp _) (by norm_num) (exp_pos _).le)
  constructor
  · rw [chi_eq (by norm_num : (1/2:ℝ) ∈ Ioo (-1:ℝ) 1),
      show 2*((1:ℝ)/2)/(1-(1/2)^2) = 4/3 by norm_num,div_le_iff₀ (by positivity)]
    linarith only [he]
  rw [chi_eq (by norm_num : (-1/2:ℝ) ∈ Ioo (-1:ℝ) 1),
    show 2*((-1:ℝ)/2)/(1-(-1/2)^2) = -(4/3) by norm_num,exp_neg,
    le_div_iff₀ (by positivity)]
  have hi := one_div_le_one_div_of_le (by norm_num) he
  rw [one_div] at hi
  linarith only [hi]

private theorem den_pos (hx : x ∈ Ioo (-1:ℝ) 1) : 0 < 1-x^2 := by
  nlinarith only [mul_pos (show 0 < 1+x by linarith [hx.1]) (sub_pos.mpr hx.2)]

theorem cutoff_d (hx : x ∈ Ioo (-1:ℝ) 1) :
    HasDerivAt chi (-slope x*chi x*(1-chi x)) x := by
  have hf : chi =ᶠ[𝓝 x] fun y => 1/(1+exp (2*y/(1-y^2))) :=
    by filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using chi_eq hy
  have hd := den_pos hx
  refine HasDerivAt.congr_of_eventuallyEq ?_ hf
  refine ((hasDerivAt_const _ (1:ℝ)).fun_div
    ((((hasDerivAt_id' x).const_mul 2).fun_div
      ((hasDerivAt_const _ (1:ℝ)).fun_sub ((hasDerivAt_id' x).fun_pow 2)) hd.ne').exp.const_add 1)
    (by positivity)).congr_deriv ?_
  rw [chi_eq hx,slope]
  norm_num
  field_simp
  ring

private theorem center_slope (hl : -1/2 ≤ x) (hu : x ≤ 1/2) : slope x ≤ 5 := by
  have hx : x^2 ≤ 1/4 := by nlinarith only [hl,hu]
  rw [slope,div_le_iff₀ (sq_pos_of_pos (show 0 < 1-x^2 by linarith))]
  nlinarith only [hx,sq_nonneg (x^2-1/4)]

private theorem slope_nonneg (x : ℝ) : 0 ≤ slope x := by unfold slope; positivity

theorem error_rate_right (hx : 0 ≤ x) (hp : P ≤ 3/4) :
    -2 ≤ slope x * (1-P-chi x) := by
  rcases le_total x (1/2) with hc|hc
  · have hb := chi_antitone hx
    rw [cutoff_zero] at hb
    have hu := center_slope (by linarith) hc
    linarith only [hu,mul_le_mul_of_nonneg_left
      (show -(1/4:ℝ) ≤ 1-P-chi x by linarith only [hb,hp]) (slope_nonneg x)]
  exact (by norm_num : (-2:ℝ) ≤ 0).trans (mul_nonneg (slope_nonneg x)
    (by linarith only [hp,(chi_antitone hc).trans cutoff_half.1]))

theorem error_rate_left (hx : x ≤ 0) (hp : 1/4 ≤ P) :
    -2 ≤ -slope x * (1-P-chi x) := by
  rcases le_total (-1/2) x with hc|hc
  · have hb := chi_antitone hx
    rw [cutoff_zero] at hb
    have hu := center_slope hc (by linarith)
    linarith only [hu,mul_le_mul_of_nonneg_left
      (show 1-P-chi x ≤ (1/4:ℝ) by linarith only [hb,hp]) (slope_nonneg x)]
  exact (by norm_num : (-2:ℝ) ≤ 0).trans (mul_nonneg_of_nonpos_of_nonpos
    (neg_nonpos.mpr (slope_nonneg x))
    (by linarith only [hp,cutoff_half.2.trans (chi_antitone hc)]))


namespace Trial

variable {p : Trial} {u : Params} {z : Bool} {y : ℝ}

theorem dx (p : Trial) (y : ℝ) : HasDerivAt p.x p.h y := by
  exact (((hasDerivAt_id' y).const_mul p.h).const_add p.l).congr_deriv (mul_one _)

theorem endpoints (p : Trial) : p.x 0 = p.l ∧ p.x 1 = p.l+p.h := by simp [Trial.x]

theorem Local.range (c : p.Local u z) : -1 ≤ p.l ∧ p.l+p.h ≤ 1 := by
  cases z with
  | false => exact ⟨(c.left rfl).1,(c.left rfl).2.1.trans zero_le_one⟩
  | true => exact ⟨(by norm_num : (-1:ℝ) ≤ 0).trans (c.right rfl).1,(c.right rfl).2.1⟩

theorem Local.span (c : p.Local u z) (hy : y ∈ Icc (0:ℝ) 1) :
    p.x y ∈ Icc p.l (p.l+p.h) :=
  ⟨le_add_of_nonneg_right (mul_nonneg c.width.le hy.1),
    add_le_add_right (mul_le_of_le_one_right c.width.le hy.2) p.l⟩

theorem Local.xmem (c : p.Local u z) (hy : y ∈ Icc (0:ℝ) 1) :
    p.x y ∈ Icc (-1:ℝ) 1 :=
  ⟨c.range.1.trans (c.span hy).1,(c.span hy).2.trans c.range.2⟩

theorem Local.xopen (c : p.Local u z) (hy : y ∈ Ioo (0:ℝ) 1) :
    p.x y ∈ Ioo (-1:ℝ) 1 :=
  ⟨c.range.1.trans_lt (lt_add_of_pos_right _ (mul_pos c.width hy.1)),
    (add_lt_add_right (mul_lt_of_lt_one_right c.width hy.2) p.l).trans_le c.range.2⟩

theorem Local.rate (c : p.Local u z) (hy : y ∈ Icc (0:ℝ) 1) :
    -2 ≤ sign z*slope (p.x y)*(1-p.P y-chi (p.x y)) := by
  cases z with
  | false =>
    rw [sign, ite_eq_right (by decide : false ≠ true),neg_one_mul]
    exact error_rate_left ((c.span hy).2.trans (c.left rfl).2.1) ((c.left rfl).2.2 y hy).1
  | true =>
    rw [sign,ite_eq_left rfl,one_mul]
    exact error_rate_right ((c.right rfl).1.trans (c.span hy).1) ((c.right rfl).2.2 y hy).2

theorem Local.cutoff_residual (c : p.Local u z) (hy : y ∈ Ioo (0:ℝ) 1) :
    |deriv p.P y + p.h*slope (p.x y)*p.P y*(1-p.P y)| ≤ p.h*δ := by
  have hx := c.xopen hy
  have hm := Ioo_subset_Icc_self hy
  have hs : 0 ≤ 1-p.side z^2 ∧ 1-p.side z^2 ≤ 1-p.x y^2 := by
    cases z with
    | false =>
      have h := c.left rfl
      have hh := c.span hm
      change 0 ≤ 1-p.l^2 ∧ 1-p.l^2 ≤ 1-p.x y^2
      constructor <;> nlinarith only [h.1,h.2.1,hh.1,hh.2]
    | true =>
      have h := c.right rfl
      have hh := c.span hm
      change 0 ≤ 1-(p.l+p.h)^2 ∧ 1-(p.l+p.h)^2 ≤ 1-p.x y^2
      constructor <;> nlinarith only [h.1,h.2.1,hh.1,hh.2]
  have hd := den_pos hx
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hd)
  rw [← abs_of_pos (sq_pos_of_pos hd),← abs_mul,abs_of_pos (sq_pos_of_pos hd)]
  have he : (1-p.x y^2)^2*(deriv p.P y + p.h*slope (p.x y)*p.P y*(1-p.P y)) =
      (1-p.x y^2)^2*deriv p.P y + 2*p.h*(1+p.x y^2)*p.P y*(1-p.P y) := by
    unfold slope
    field_simp
  rw [he]
  refine (c.cutoff y hm).trans ?_
  rw [mul_comm _ (p.h*δ),mul_right_comm p.h]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs.1 hs.2 2) (mul_nonneg c.width.le δ_pos.le)

end Trial
end HawkingRadiation.ProfileCert
