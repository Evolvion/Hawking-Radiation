import HawkingRadiation.ReferenceWaveShiftPhase

/-! # Kernel estimates for the logarithmic inner correction

Scaling by s makes the two singular factors regular: s times
the charged radius increment and s² times its derivative are
uniformly close to their extremal values.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

variable {e : Exterior} {k t α δ μ r s N D : ℝ}

def factor (s : ℝ) := 4*π*s/(exp (4*π*s)-1)

theorem factor_mem (hs : 0 < s) : 0 ≤ factor s ∧ factor s ≤ 1 ∧ |factor s-1| ≤ 4*π*s := by
  let z := 4*π*s
  have hz : 0 < z := by unfold z; positivity
  have hp := Spectrum.exp_sub_one_pos hz
  have h₀ : factor s = z/(exp z-1) := rfl
  have h₁ : factor s ≤ 1 := (div_le_one hp).mpr (by linarith [add_one_le_exp z])
  refine ⟨div_nonneg hz.le hp.le,h₁,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr h₁),h₀]
  change -(z/(exp z-1)-1) ≤ z
  have he := mul_le_mul_of_nonneg_left (add_one_le_exp (-z)) (exp_pos z).le
  rw [exp_neg,mul_inv_cancel₀ (exp_pos z).ne'] at he
  rw [neg_sub,sub_le_comm,le_div_iff₀ hp]
  linarith

theorem W_scaled (hs : 0 < s) :
    0 ≤ s^2*W s ∧ s^2*W s ≤ 5 ∧ |s^2*W s-1| ≤ 12*π*s := by
  have hp := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  have he : s^2*W s = factor s^2+4*π*s*factor s := by
    unfold W factor
    field_simp
    ring
  have hf := factor_mem hs
  refine ⟨mul_nonneg (sq_nonneg _) (Density.W_pos hs).le,?_,?_⟩
  · have hh := (le_div_iff₀ (sq_pos_of_pos hs)).mp (Density.W_upper hs)
    linarith
  · have hx : |factor s^2-1| ≤ 4*π*s*2 := by
      rw [show factor s^2-1 = (factor s-1)*(factor s+1) by ring,abs_mul,
        abs_of_nonneg (add_nonneg hf.1 zero_le_one)]
      exact mul_le_mul hf.2.2 (by linarith [hf.2.1]) (by linarith [hf.1]) (by positivity)
    rw [he,abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,
      mul_nonneg (show 0 ≤ 4*π*s by positivity) hf.1,
      mul_le_of_le_one_right (show 0 ≤ 4*π*s by positivity) hf.2.1, mul_pos pi_pos hs]

theorem W_far (hs : 1 ≤ s) : W s ≤ 54/s^3 := by
  let z := 4*π*s
  have hs' := zero_lt_one.trans_le hs
  have hp : 1 ≤ 4*π := by linarith [pi_gt_three]
  have hz : 1 ≤ z := one_le_mul_of_one_le_of_one_le hp hs
  have hl := zero_lt_one.trans_le hz
  let y := 1/(exp z - 1)
  have he : 0 < y := one_div_pos.mpr (Spectrum.exp_sub_one_pos hl)
  have hy : y ≤ 1 := (div_le_one (Spectrum.exp_sub_one_pos hl)).mpr
    (by linarith [add_one_le_exp z])
  have hm : y ≤ 27/z^3 := by
    have hh := pow_le_pow_left₀ (by positivity) (add_one_le_exp (z/3)) 3
    rw [← Real.exp_nat_mul] at hh
    norm_num at hh
    rw [show 3*(z/3) = z by ring] at hh
    rw [div_le_div_iff₀ (Spectrum.exp_sub_one_pos hl) (by positivity)]
    nlinarith
  have hu : W s = (4*π)^2*(y+y^2) := by
    change (4*π)^2 * exp z / (exp z-1)^2 = _
    have ht := Spectrum.exp_sub_one_pos hl
    unfold y
    field_simp
    ring
  rw [hu]
  refine (mul_le_mul_of_nonneg_left (show y+y^2 ≤ 54/z^3 by
    rw [show 54/z^3 = 2*(27/z^3) by ring]
    nlinarith) (sq_nonneg (4*π))).trans ?_
  unfold z
  field_simp
  linarith

theorem radius (h : Profile e t α δ μ) (hs : start δ ≤ s) :
    rad δ s-1 ≤ (1/α)*(t/s) ∧
    |rad δ s-1-1/e.A 1*(t/s)| ≤ 4*π*(1/α)*(t/s)*s := by
  have hv := h.start_pos.trans_le hs
  have ht := h.time
  have ha := h.positive
  have hx := e.A_pos (r := 1) le_rfl
  have hd := Spectrum.exp_sub_one_pos (show 0 < 4*π*s by positivity)
  have he : rad δ s-1 = factor s*(1/e.A 1)*(t/s) := by
    rw [rad,add_sub_cancel_left,factor]
    field_simp
    exact h.charge_eq
  constructor
  · exact ((le_div_iff₀ hv).mpr (h.rad_bound hs)).trans_eq (by ring)
  · rw [he,show factor s*(1/e.A 1)*(t/s)-1/e.A 1*(t/s) =
      (factor s-1)*(1/e.A 1)*(t/s) by ring,abs_mul,abs_mul,abs_of_pos (by positivity : 0 < t/s),
      abs_of_pos (by positivity : 0 < 1/e.A 1)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul (factor_mem hv).2.2
      (one_div_le_one_div_of_le ha h.floor) (by positivity) (by positivity))
      (show 0 ≤ t/s by positivity)).trans_eq (by ring)

def drift (A b k : ℝ) := 2*Finite.bMinus A b * k^2
def leading (A k s : ℝ) := 4*sin (k*s)^2*W s/A

theorem leading_integral (k A : ℝ) :
    (∫ s in Ioi 0, leading A k s) = loss k/A := by
  unfold leading loss
  rw [integral_div,← integral_const_mul]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  dsimp only
  rw [mul_assoc (2:ℝ) k,cos_two_mul']
  rw [show cos (k*s)^2 = 1-sin (k*s)^2 by linarith only [sin_sq_add_cos_sq (k*s)]]
  ring

theorem leading_integrable (hk : 0 < k) {A : ℝ} (ha : 0 < A) :
    IntegrableOn (leading A k) (Ioi 0) := by
  by_contra hn
  have hh := leading_integral k A
  rw [integral_undef hn,loss_eq hk] at hh
  have hv := Spectrum.b_pos hk
  exact (by positivity : 0 < 4*π*Spectrum.b k/A).ne hh

theorem leading_bound (hk : 0 < k) {A : ℝ} (ha : 0 < A) (hs : 0 < s) :
    |leading A k s| ≤ 20*k^2/A := by
  have hp := Density.W_pos hs
  rw [leading,abs_of_nonneg (by positivity)]
  have he := pow_le_pow_left₀ (abs_nonneg _) ((abs_sin_le_abs).trans_eq
    (abs_of_pos (mul_pos hk hs))) 2
  rw [sq_abs] at he
  exact (div_le_div_of_nonneg_right (mul_le_mul
    (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 4)) (Density.W_upper hs)
    hp.le (by positivity)) ha.le).trans_eq (by field_simp; norm_num)

end HawkingRadiation.ReferenceWave.Inner
