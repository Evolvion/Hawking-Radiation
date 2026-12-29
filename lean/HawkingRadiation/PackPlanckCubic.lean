import HawkingRadiation.PackPlanckExp

/-! # The polynomial numerator and the thermal residual -/

open Real Set
noncomputable section
namespace HawkingRadiation.Pack.Planck

def powers (c d : ℚ) : List ℚ :=
  [15*c^3/p^4,45*c^2*d/p^4,45*c*d^2/p^4,15*d^3/p^4]

def factor (c d : ℚ) := (powers c d).map fixed

private def sumQ (x : ℝ) : List ℚ → ℝ
  | [] => 0
  | a::v => a + x*sumQ x v

variable {c d : ℚ} {x K k w : ℝ}

private theorem rounding (u : List ℚ) (hx : |x| ≤ 1) :
    |val x (u.map fixed)-sumQ x u| ≤ (u.length:ℝ)/unit := by
  induction u with
  | nil => simp [val,sumQ]
  | cons a u ih =>
    have he : |(fixed a:ℝ)/unit-(a:ℝ)| ≤ 1/(unit:ℝ) := by
      rw [div_sub' unit_pos.ne',abs_div,abs_of_pos unit_pos]
      exact div_le_div_of_nonneg_right (fixed_err _) unit_pos.le
    rw [List.map_cons,val,sumQ,List.length_cons,Nat.cast_succ,add_sub_add_comm,← mul_sub]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul]
    exact (add_le_add he (mul_le_mul hx ih (abs_nonneg _) zero_le_one)).trans_eq (by ring)

theorem factor_error (c d : ℚ) (hx : |x| ≤ 1) :
    |val x (factor c d) - cubic (arg c d x)| ≤ 1/10^32 := by
  have he : sumQ x (powers c d) = cubic (arg c d x) := by
    simp only [powers,sumQ,cubic,arg]
    push_cast
    ring
  rw [← he]
  exact (rounding (powers c d) hx).trans (by norm_num [powers,unit])

theorem proxy_eq (h : K ∈ Icc (1/2000000:ℝ) 80) :
    (1-exp (-K))*proxy K = cubic K*exp (-K) := by
  have hK := (by norm_num : (0:ℝ) < 1/2000000).trans_le h.1
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hK)
  rw [proxy,exp_neg]
  field_simp

theorem residual_bound (h : valid c d) (hx : |x| ≤ 1)
    (hw : |w| ≤ 32768)
    (hr : |(1-val x (decay c d))*w-val x (factor c d)*val x (decay c d)| ≤ 1/10^25) :
    |w-proxy (arg c d x)| ≤ 1/10^17 := by
  let K := arg c d x
  let E := val x (decay c d)
  let F := val x (factor c d)
  have hk : K ∈ Icc (1/2000000:ℝ) 80 := arg_range h hx
  have he : |E-exp (-K)| ≤ 1/10^31 := decay_bound h hx
  have hf : |F-cubic K| ≤ 1/10^32 := factor_error c d hx
  have he' : |E| ≤ 2 := by
    have hn := (abs_sub_abs_le_abs_sub _ _).trans he
    rw [abs_of_pos (exp_pos _)] at hn
    linarith only [hn,exp_le_one_iff.mpr (neg_nonpos.mpr
      ((by norm_num : (0:ℝ) ≤ 1/2000000).trans hk.1))]
  have hh : |w+cubic K| ≤ 32768+10^6 :=
    (abs_add_le ..).trans (add_le_add hw (by
      rw [abs_of_nonneg (cubic_range hk).1]; exact (cubic_range hk).2))
  have hl := bose_lower hk
  have hp := (by norm_num : (0:ℝ) < 1/4000000).trans_le hl
  have ht : (1-exp (-K))*(w-proxy K) =
      ((1-E)*w-F*E) + (E-exp (-K))*(w+cubic K) + (F-cubic K)*E := by
    rw [mul_sub,proxy_eq hk]
    ring
  apply le_of_mul_le_mul_left _ hp
  rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,ht]
  refine (abs_add_le ..).trans ?_
  apply le_trans (add_le_add (abs_add_le ..) le_rfl)
  rw [abs_mul,abs_mul]
  refine (add_le_add (add_le_add hr (mul_le_mul he hh (abs_nonneg _) (by norm_num)))
    (mul_le_mul hf he' (abs_nonneg _) (by norm_num))).trans ?_
  linarith only [hl]

theorem weight_bound (h : valid c d) (hx : |x| ≤ 1) (hk : k = arg c d x * scale)
    (hw : |w| ≤ 32768)
    (hr : |(1-val x (decay c d))*w-val x (factor c d)*val x (decay c d)| ≤ 1/10^25) :
    |weight k-w| ≤ 1/10^16 := by
  have hv := residual_bound h hx hw hr
  rw [abs_sub_comm] at hv
  exact (abs_sub_le _ _ _).trans
    ((add_le_add (proxy_error (arg_range h hx) hk) hv).trans (by norm_num))

end HawkingRadiation.Pack.Planck
