import HawkingRadiation.TransitionIdentity

/-! # Pointwise bounds for the geometric response kernels

The ratio to the squared charged speed remains bounded right down
to the horizon. Both controls have an inverse-radius tail.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

variable {a b s r τ x y : ℝ}

theorem rn_speed_bounds (hτ : τ ∈ Ioc (0:ℝ) 1) (hr : 1 < r) :
    0 < Layer.RN τ r ∧ Layer.RN τ r ≤ 1 ∧ τ*(1-1/r) ≤ Layer.RN τ r := by
  have hp := zero_lt_one.trans hr
  have hx : 0 < 1-1/r := sub_pos.mpr ((div_lt_one hp).mpr hr)
  have hy : 1-1/r ≤ 1 := sub_le_self _ (by positivity)
  have hz : τ ≤ 1-(1-τ)/r := by
    have := div_le_self (sub_nonneg.mpr hτ.2) hr.le
    linarith
  have hw : 1-(1-τ)/r ≤ 1 := sub_le_self _ (div_nonneg (sub_nonneg.mpr hτ.2) hp.le)
  unfold Layer.RN
  refine ⟨mul_pos hx (hτ.1.trans_le hz),?_,?_⟩
  · exact (mul_le_of_le_one_right hx.le hw).trans hy
  rw [mul_comm τ]
  exact mul_le_mul_of_nonneg_left hz hx.le

def annulusFloor (a τ : ℝ) := τ*(1-1/a)

def controlConstant (a b τ : ℝ) := 8*b/(annulusFloor a τ)^2

theorem annulusFloor_pos (ha : 1 < a) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    0 < annulusFloor a τ :=
  mul_pos hτ.1 (sub_pos.mpr ((div_lt_one (zero_lt_one.trans ha)).mpr ha))

theorem annulusFloor_le (ha : 1 < a) (hτ : τ ∈ Ioc (0:ℝ) 1) (hr : a ≤ r) :
    annulusFloor a τ ≤ Layer.RN τ r := by
  have he := one_div_le_one_div_of_le (zero_lt_one.trans ha) hr
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left he 1) hτ.1.le).trans
    (rn_speed_bounds hτ (ha.trans_le hr)).2.2

theorem controlConstant_pos (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    0 < controlConstant a b τ := by
  have hp := annulusFloor_pos ha hτ
  have hb := zero_lt_one.trans (ha.trans hab)
  unfold controlConstant
  positivity

private theorem outer_formula (hs : 1 < s) (hr : s ≤ r) (x : ℝ) :
    hu r s x * r = (s-1)*((s+1)/r - 2) + s*(4-5*(s/r))*x := by
  have hp := zero_lt_one.trans hs
  have hq := hp.trans_le hr
  rw [hu,ite_eq_right hr.not_gt]
  field_simp
  ring

private theorem slope_bound (hs : 1 < s) (hr : s ≤ r) :
    |s*(4-5*(s/r))| ≤ 4*s := by
  have hp := zero_lt_one.trans hs
  have hq := hp.trans_le hr
  have hu : s/r ≤ 1 := (div_le_one hq).mpr hr
  have hd : 0 ≤ s/r := by positivity
  rw [abs_mul,abs_of_pos hp,mul_comm (4:ℝ)]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [abs_le]
  constructor <;> linarith

private theorem outer_bound (hs : 1 < s) (hr : s ≤ r) (hx : x ∈ Icc (0:ℝ) 1) :
    (|hu r s x|+|hv r s|)*r ≤ 8*s := by
  have hp := zero_lt_one.trans hs
  have hq := hp.trans_le hr
  have h₁ : |(s-1)*((s+1)/r - 2)| ≤ 2*s := by
    rw [abs_mul,abs_of_pos (sub_pos.mpr hs)]
    have hd : 0 ≤ (s+1)/r := by positivity
    have hu : (s+1)/r ≤ 2 := (div_le_iff₀ hq).mpr (by linarith)
    have hh : |(s+1)/r - 2| ≤ 2 := by rw [abs_le]; constructor <;> linarith
    exact (mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr hs.le)).trans (by linarith)
  have h₂ : |s*(4-5*(s/r))*x| ≤ 4*s := by
    rw [abs_mul,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) hx.2).trans (slope_bound hs hr)
  have h₃ : |hv r s| * r ≤ 2*s := by
    rw [hv,max_eq_left (sub_nonneg.mpr hr),abs_div,abs_mul,abs_mul,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ)<2),abs_of_pos hp,abs_of_nonneg (sub_nonneg.mpr hr),
      abs_of_pos (sq_pos_of_pos hq)]
    field_simp
    nlinarith
  rw [add_mul,show |hu r s x| * r = |hu r s x*r| by rw [abs_mul,abs_of_pos hq],
    outer_formula hs hr]
  have h₄ := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  linarith only [h₃,h₄]

private theorem cost_floor (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) (hr : a ≤ r) :
    8*b ≤ controlConstant a b τ * (Layer.RN τ r)^2 := by
  have hp := annulusFloor_pos ha hτ
  have hb := zero_lt_one.trans (ha.trans hab)
  have he := pow_le_pow_left₀ hp.le (annulusFloor_le ha hτ hr) 2
  unfold controlConstant
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hp)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

theorem control_dominated (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Icc a b) (hr : 1 < r) (hx : x ∈ Icc (0:ℝ) 1) :
    |hu r s x| + |hv r s| ≤ controlConstant a b τ * (Layer.RN τ r)^2 / r := by
  have hp := zero_lt_one.trans hr
  have hb := zero_lt_one.trans (ha.trans hab)
  have hf := annulusFloor_pos ha hτ
  apply (le_div_iff₀ hp).mpr
  rcases le_or_gt s r with h|h
  · exact (outer_bound (ha.trans_le hs.1) h hx).trans
      ((mul_le_mul_of_nonneg_left hs.2 (by norm_num : (0:ℝ) ≤ 8)).trans
        (cost_floor ha hab hτ (hs.1.trans h)))
  rw [hu,ite_eq_left h,hv,max_eq_right (sub_nonpos.mpr h.le),mul_zero,zero_div,abs_zero,
    add_zero,abs_neg,abs_of_nonneg (sq_nonneg _)]
  have he : annulusFloor a τ ≤ τ :=
    mul_le_of_le_one_right hτ.1.le (sub_le_self _ (one_div_nonneg.mpr (zero_lt_one.trans ha).le))
  have hg : 0 ≤ 1-1/r := sub_nonneg.mpr ((div_le_one hp).mpr hr.le)
  have hl := (mul_le_mul_of_nonneg_right he hg).trans (rn_speed_bounds hτ hr).2.2
  have hh := pow_le_pow_left₀ (mul_nonneg hf.le hg) hl 2
  have hk : r ≤ 8*b := by linarith [hs.2]
  unfold controlConstant
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hf)]
  exact (show (1-1/r)^2*r*(annulusFloor a τ)^2 =
    r*(annulusFloor a τ*(1-1/r))^2 by ring).trans_le
      (mul_le_mul hk hh (sq_nonneg _) (by positivity))

theorem control_lipschitz (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1)
    (hs : s ∈ Icc a b) (hr : 1 < r) (x y : ℝ) :
    |hu r s x - hu r s y| ≤ controlConstant a b τ * (Layer.RN τ r)^2 / r * |x-y| := by
  have hp := zero_lt_one.trans hr
  have hc := controlConstant_pos ha hab hτ
  rcases lt_or_ge r s with h|h
  · rw [hu,hu,ite_eq_left h,ite_eq_left h,sub_self,abs_zero]
    positivity
  have h₁ := ha.trans_le hs.1
  have h₂ : |s*(4-5*(s/r))| ≤ controlConstant a b τ * (Layer.RN τ r)^2 :=
    (slope_bound h₁ h).trans ((show 4*s ≤ 8*b by linarith [hs.2]).trans
      (cost_floor ha hab hτ (hs.1.trans h)))
  rw [div_mul_eq_mul_div,le_div_iff₀ hp,
    show |hu r s x - hu r s y| * r = |(hu r s x - hu r s y)*r| by rw [abs_mul,abs_of_pos hp],
    sub_mul,outer_formula h₁ h x,outer_formula h₁ h y,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)

theorem control_bound {a b τ : ℝ} (ha : 1 < a) (hab : a < b) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ s ∈ Icc a b, ∀ r : ℝ, 1 < r →
      (|hu r s (Layer.RN τ s)|+|hv r s|) / (Layer.RN τ r)^2 ≤ C / r := by
  refine ⟨controlConstant a b τ,controlConstant_pos ha hab hτ,?_⟩
  intro s hs r hr
  have hp := zero_lt_one.trans hr
  have hf := rn_speed_bounds hτ (ha.trans_le hs.1)
  rw [div_le_div_iff₀ (sq_pos_of_pos (rn_speed_bounds hτ hr).1) hp]
  exact (le_div_iff₀ hp).mp (control_dominated ha hab hτ hs hr ⟨hf.1.le,hf.2.1⟩)

end HawkingRadiation.Response
