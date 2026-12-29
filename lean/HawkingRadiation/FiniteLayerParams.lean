import HawkingRadiation.FiniteLayerData
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Exact smooth lapse profiles for the finite spherical comparisons -/

open Real Set
open scoped ContDiff
noncomputable section

namespace HawkingRadiation.FiniteLayer

/-- Smooth cutoff decreasing from one to zero on the interval [-1, 1]. -/
def chi (x : ℝ) :=
  expNegInvGlue (1-x) / (expNegInvGlue (1-x) + expNegInvGlue (1+x))

private theorem denom_pos (x : ℝ) :
    0 < expNegInvGlue (1-x) + expNegInvGlue (1+x) := by
  rcases lt_or_ge x 1 with h|h
  · exact add_pos_of_pos_of_nonneg (expNegInvGlue.pos_of_pos (sub_pos.mpr h))
      (expNegInvGlue.nonneg _)
  exact add_pos_of_nonneg_of_pos (expNegInvGlue.nonneg _)
    (expNegInvGlue.pos_of_pos (by linarith))

theorem chi_smooth : ContDiff ℝ ∞ chi := by
  have hm : ContDiff ℝ ∞ (fun x : ℝ => expNegInvGlue (1-x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)
  have hp : ContDiff ℝ ∞ (fun x : ℝ => expNegInvGlue (1+x)) :=
    expNegInvGlue.contDiff.comp (contDiff_const.add contDiff_id)
  exact hm.div (hm.add hp) fun x => (denom_pos x).ne'

theorem chi_antitone : Antitone chi := by
  intro x y h
  rw [chi,chi,div_le_div_iff₀ (denom_pos y) (denom_pos x),mul_add,mul_add,
    mul_comm (expNegInvGlue (1-y)) (expNegInvGlue (1-x))]
  exact add_le_add le_rfl (mul_le_mul
    (expNegInvGlue.monotone (sub_le_sub_left h _))
    (expNegInvGlue.monotone (by linarith))
    (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

theorem chi_left {x : ℝ} (h : x ≤ -1) : chi x = 1 := by
  refine (div_eq_one_iff_eq (denom_pos x).ne').mpr ?_
  rw [expNegInvGlue.zero_of_nonpos (show 1+x ≤ 0 by linarith),add_zero]

theorem chi_right {x : ℝ} (h : 1 ≤ x) : chi x = 0 := by
  rw [chi,expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr h),zero_div]

/-- On the open layer this is the exact expression in the wave verifier. -/
theorem chi_eq {x : ℝ} (hx : x ∈ Ioo (-1:ℝ) 1) :
    chi x = 1 / (1 + exp (2*x/(1-x^2))) := by
  have hm := sub_pos.mpr hx.2
  have hp : 0 < 1+x := by linarith [hx.1]
  have he : expNegInvGlue (1+x) = expNegInvGlue (1-x) * exp (2*x/(1-x^2)) := by
    simp only [expNegInvGlue,ite_eq_right hm.not_ge,ite_eq_right hp.not_ge,← exp_add]
    congr 1
    rw [show 1-x^2 = (1-x)*(1+x) by ring]
    field_simp
    ring
  rw [chi,he,← mul_one_add,div_mul_eq_div_div,div_self (expNegInvGlue.pos_of_pos hm).ne']

/-- Center c, half-width d and integrated logarithmic lapse increase L. -/
def lapse (c d L r : ℝ) := exp (-L * chi ((r-c)/d))

theorem lapse_smooth (c d L : ℝ) : ContDiff ℝ ∞ (lapse c d L) :=
  contDiff_exp.comp (contDiff_const.mul (chi_smooth.comp
    ((contDiff_id.sub contDiff_const).div_const d)))

theorem lapse_mono {c d L : ℝ} (hd : 0 < d) (hl : 0 ≤ L) :
    Monotone (lapse c d L) := by
  intro x y h
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left
    (chi_antitone (div_le_div_of_nonneg_right (sub_le_sub_right h c) hd.le))
    (neg_nonpos.mpr hl)

theorem lapse_left {c d L r : ℝ} (hd : 0 < d) (hr : r ≤ c-d) :
    lapse c d L r = exp (-L) := by
  rw [lapse,chi_left ((div_le_iff₀ hd).mpr (by linarith)),mul_one]

theorem lapse_right {c d L r : ℝ} (hd : 0 < d) (hr : c+d ≤ r) :
    lapse c d L r = 1 := by
  rw [lapse,chi_right ((le_div_iff₀ hd).mpr (by linarith)),mul_zero,exp_zero]

theorem lapse_eq {c d L r : ℝ} (hd : 0 < d) (hr : r ∈ Ioo (c-d) (c+d)) :
    lapse c d L r = exp (-L / (1 + exp (2*((r-c)/d)/(1-((r-c)/d)^2)))) := by
  have hx : (r-c)/d ∈ Ioo (-1:ℝ) 1 :=
    ⟨(lt_div_iff₀ hd).mpr (by linarith only [hr.1]),
     (div_lt_iff₀ hd).mpr (by linarith only [hr.2])⟩
  rw [lapse,chi_eq hx,← mul_div_assoc,mul_one]

private theorem core_product {a : ℝ} (ha : 0 < a) (τ : ℝ) :
    a * (1-τ/a) = a-τ := by
  rw [mul_sub,mul_one,mul_div_cancel₀ _ ha.ne']

/-- The same strict margin controls positivity of the charge and the
contraction estimate. Only its worst endpoint needs to be checked. -/
private theorem margins {τ τ₁ a a₀ R : ℝ} (ht : 0 < τ) (ht₁ : τ ≤ τ₁)
    (ha : a₀ ≤ a) (hg : τ₁ < a₀) (hR : 1 < R)
    (h : 5*R*(R-1)*(1-a₀) < (a₀-τ₁)*a₀^2) :
    0 < 1-τ/a ∧ 5*R*(R-1)*(1-a)/a^3 < 1 ∧
    0 < a*(1-τ/a) - 5*R*(R-1)/a^2*(1-a) := by
  have ha₀ := (ht.trans_le ht₁).trans hg
  have hp := ha₀.trans_le ha
  have hu := (ht₁.trans_lt hg).trans_le ha
  have hc : 0 ≤ 5*R*(R-1) :=
    mul_nonneg (mul_nonneg (by norm_num) (zero_lt_one.trans hR).le) (sub_nonneg.mpr hR.le)
  have he : 5*R*(R-1)*(1-a) < (a-τ)*a^2 := by
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_left ha 1) hc).trans_lt (h.trans_le ?_)
    exact mul_le_mul (sub_le_sub ha ht₁) (pow_le_pow_left₀ ha₀.le ha 2)
      (sq_nonneg _) (sub_nonneg.mpr hu.le)
  refine ⟨sub_pos.mpr ((div_lt_one hp).mpr hu),?_,?_⟩
  · rw [div_lt_one (pow_pos hp 3)]
    linarith only [he,mul_pos ht (sq_pos_of_pos hp)]
  rw [core_product hp, sub_pos,div_mul_eq_mul_div,div_lt_iff₀ (sq_pos_of_pos hp)]
  exact he

/-- Smooth outer release centered at 6.4 with half-width 0.05. -/
def outer (τ L : ℝ) (ht : τ ∈ Icc (0.056:ℝ) 0.0568) (hl : L ∈ Icc (0:ℝ) 0.002) :
    Data := by
  have ha : 0.998 ≤ exp (-L) := by linarith only [hl.2,add_one_le_exp (-L)]
  have he := margins (by linarith only [ht.1] : 0 < τ) ht.2 ha (by norm_num)
    (by norm_num : (1:ℝ) < 6.45) (by norm_num)
  exact {
    A := lapse 6.4 0.05 L
    lo := 6.35
    R := 6.45
    a := exp (-L)
    q := 1-τ/exp (-L)
    M := 0
    smooth := lapse_smooth _ _ _
    mono := lapse_mono (by norm_num) hl.1
    left := fun r hr => lapse_left (by norm_num) (by linarith)
    right := fun r hr => lapse_right (by norm_num) (by linarith)
    lo_gt := by norm_num
    ordered := by norm_num
    apos := exp_pos _
    qpos := he.1
    Mn := le_rfl
    small := he.2.1
    lower := he.2.2
    upper := by
      rw [core_product (exp_pos _)]
      linarith only [ht.1,exp_le_one_iff.mpr (neg_nonpos.mpr hl.1)]
    cap := by
      intro s hs h _ hh
      have hs' : 0 < s := by linarith only [hs.1]
      have hsq : 1/2 ≤ exp (-L)^2 := by
        linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.998) ha 2]
      have hu : s ≤ 5*h := by
        have hx := mul_le_mul_of_nonneg_right hsq (by linarith only [hs.1] : 0 ≤ s-2)
        linarith only [hx,hh,hs.1]
      linarith only [mul_le_mul_of_nonneg_left hu hs'.le]
  }

theorem outer_temp (τ L : ℝ) (ht : τ ∈ Icc (0.056:ℝ) 0.0568) (hl : L ∈ Icc (0:ℝ) 0.002) :
    (outer τ L ht hl).temp = τ := by
  change exp (-L) * (1-(1-τ/exp (-L))) = τ
  rw [sub_sub_cancel,mul_div_cancel₀ _ (exp_pos _).ne']

private theorem hot_lapse : 0.904 ≤ exp (-0.1) := by
  have he := (abs_le.mp (exp_bound (by norm_num : |(-0.1:ℝ)| ≤ 1) (by decide : 0 < 5))).1
  norm_num [Finset.sum_range_succ,Nat.factorial] at he
  linarith only [he]

/-- Smooth near-horizon layer centered at 1.0001 with half-width 0.00005. -/
def hot : Data := by
  have he := margins (by norm_num : (0:ℝ) < 0.9) le_rfl hot_lapse (by norm_num)
    (by norm_num : (1:ℝ) < 1.00015) (by norm_num)
  exact {
    A := lapse 1.0001 0.00005 0.1
    lo := 1.00005
    R := 1.00015
    a := exp (-0.1)
    q := 1-0.9/exp (-0.1)
    M := 2
    smooth := lapse_smooth _ _ _
    mono := lapse_mono (by norm_num) (by norm_num)
    left := fun r hr => lapse_left (by norm_num) (by linarith)
    right := fun r hr => lapse_right (by norm_num) (by linarith)
    lo_gt := by norm_num
    ordered := by norm_num
    apos := exp_pos _
    qpos := he.1
    Mn := by norm_num
    small := he.2.1
    lower := he.2.2
    upper := by
      rw [core_product (exp_pos _)]
      linarith only [hot_lapse]
    cap := by
      intro s hs h hn _
      have hp : 0 ≤ s := by linarith only [hs.1]
      linarith only [pow_le_pow_left₀ hp hs.2 2,mul_nonneg hp hn]
  }

theorem hot_temp : hot.temp = 9/10 := by
  change exp (-0.1) * (1-(1-0.9/exp (-0.1))) = 9/10
  rw [sub_sub_cancel,mul_div_cancel₀ _ (exp_pos _).ne']
  norm_num

end HawkingRadiation.FiniteLayer
