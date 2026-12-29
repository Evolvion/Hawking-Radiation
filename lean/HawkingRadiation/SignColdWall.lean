import HawkingRadiation.SignColdSpeed

/-! # A common low-frequency estimate from radial speed and tail control -/

open Filter Set Real MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.WaveCert.ColdSpeed

open Transfer

variable {g : ℝ → ℝ} {k t r a b x : ℝ} {P Q : Solution g k (Ioi t)}

private theorem velocity_one (ht : 0 < t) (hi : Incoming Q) (hr : 1 < r) :
    ‖Q.velocity (t*r)‖ ≤ 1 := by
  have hh := ((hi.contracts ht (radius ht hr)).rows).2
  rw [Complex.normSq_eq_norm_sq] at hh
  exact (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (hh.trans_eq (one_pow 2).symm)

theorem low_field_start (ht : 0 < t) (hi : Incoming Q) : 9/10 ≤ ‖Q.field (t*(21/20))‖ := by
  let x := t*(21/20)
  let u := Q.field x
  let v := Q.velocity x
  have ha : wedge u v = -(t/x)^2 :=
    hi.area ht (radius ht (by norm_num : (1:ℝ) < 21/20))
  have he : (conj u*v).im = wedge u v := by simp [wedge,Complex.mul_im]; ring
  have hs := Complex.abs_im_le_norm (conj u*v)
  rw [he,ha,abs_neg,abs_of_nonneg (sq_nonneg _),norm_mul,Complex.norm_conj] at hs
  have hv : ‖v‖ ≤ 1 := velocity_one ht hi (by norm_num)
  have hx : t/x = 20/21 := by unfold x; field_simp
  rw [hx] at hs
  exact le_trans (by norm_num) (hs.trans (mul_le_of_le_one_right (norm_nonneg _) hv))

theorem drift (hk : 0 < k) (ht : 0 < t) (hi : Incoming Q)
    (ha : 1 < a) (hb : a ≤ b) {m : ℝ} (hm : 0 < m) (hg : ∀ s ∈ Icc a b, m ≤ g (t*s)) :
    ‖Q.field (t*a) - Q.field (t*b)‖ ≤
      t*k/m*(b-a) := by
  let f (s : ℝ) := Q.field (t*s)
  let d (s : ℝ) := (t*k/(g (t*s))) • Q.velocity (t*s)
  have hd : ∀ s ∈ Icc a b, HasDerivWithinAt f (d s) (Icc a b) s := by
    intro s hs
    have hh := col_deriv Q ht (ha.trans_le hs.1)
    have he := (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt s hh
    change HasDerivAt f (d s - (2/s) • (0:ℂ)) s at he
    rw [smul_zero,sub_zero] at he
    exact he.hasDerivWithinAt
  have hv : ∀ s ∈ Icc a b, ‖d s‖ ≤ t*k/m := by
    intro s hs
    have hx := ha.trans_le hs.1
    have hf := hm.trans_le (hg s hs)
    unfold d
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ t*k/(g (t*s)))]
    refine (mul_le_of_le_one_right (by positivity) (velocity_one ht hi hx)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hm (hg s hs)
  have he := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd hv (left_mem_Icc.mpr hb) (right_mem_Icc.mpr hb)
  rw [norm_sub_rev]
  simpa only [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hb)]
    using he

theorem low_field_wall (h : ColdSpeed g t) (ht : 0 < t) (hk : 0 < k)
    (hi : Incoming Q) (hw : t*k ≤ 1/1000000) (hr : t*k*r = 1/2) :
    33/100 ≤ ‖Q.field (t*r)‖ := by
  have ha : 50 ≤ r := by
    apply le_of_mul_le_mul_left _ (mul_pos ht hk)
    linarith
  have h₁ := drift hk ht hi (by norm_num) (by norm_num) (by norm_num) h.near
  have h₂ := drift hk ht hi (by norm_num) ha (by norm_num : (0:ℝ) < 19/20)
    (fun s hs => h.far s hs.1)
  have h₃ := (norm_sub_norm_le ..).trans h₁
  have h₄ := (norm_sub_norm_le ..).trans h₂
  linarith only [mul_pos ht hk,hr,hw,h₃,h₄,low_field_start ht hi]

private theorem exp_tiny {s : ℝ} (hs : s ≤ 1/1000) : exp s ≤ 26/25 := by
  have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (-s)) (exp_pos s).le
  rw [← exp_add,neg_add_cancel,exp_zero] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hs (exp_pos s).le]

theorem low_row_wall (hk : 0 < k) (hg : Speed g t) (ho : Outgoing P)
    (hx : t < x) (hz : k*x = 1/2) (hs : tail g x / k ≤ 1/1000) :
    ‖P.B x‖ ≤ 51/100 := by
  have hf := ho.field_bound hg hk hx
  have he : ‖P.B x‖^2 = (k*x)^2*(x^2*Complex.normSq (P.field x)) := by
    rw [← Complex.normSq_eq_norm_sq,Solution.B,Complex.normSq_mul,Complex.normSq_ofReal]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 51/100)).mp
  rw [he,hz]
  linarith only [hf,exp_tiny hs]

theorem W_wall (ht : 0 < t) (hk : 0 < k) (hg : Speed g t)
    (ho : Outgoing P) (hi : Incoming Q) (hr : 1 < r) (hz : t*k*r = 1/2)
    (hs : tail g (t*r)/k ≤ 1/1000) (hf : 33/100 ≤ ‖Q.field (t*r)‖)
    (hx : t < x) : 3/20 ≤ ‖P.W Q x‖ := by
  have he := radius ht hr
  have hz' : k*(t*r) = 1/2 := by linarith only [hz]
  have h := field_le ho hi ht he
  rw [hz'] at h
  have hu := h.trans (mul_le_mul_of_nonneg_right (low_row_wall hk hg ho he hz' hs)
    (norm_nonneg _))
  rw [P.W_eq Q ht.le hx he]
  linarith only [hu,hf]

/-- A common positive Wronskian floor for all smooth comparison layers
and their charged reference exteriors. -/
theorem W_lower (h : ColdSpeed g t) (ht : 0 < t) (hk : 0 < k) (hg : Speed g t)
    (ho : Outgoing P) (hi : Incoming Q) (hw : t*k ≤ 1/1000000) (hx : t < x) :
    3/20 ≤ ‖P.W Q x‖ := by
  let r := (1/2)/(t*k)
  have hr : 1 < r := (one_lt_div (mul_pos ht hk)).mpr (by linarith)
  have hz : t*k*r = 1/2 := mul_div_cancel₀ _ (mul_pos ht hk).ne'
  exact W_wall ht hk hg ho hi hr hz (h.small hk hw (by linarith only [hz]))
    (h.low_field_wall ht hk hi hw hz) hx

theorem D_upper (h : ColdSpeed g t) (ht : 0 < t) (hk : 0 < k) (hg : Speed g t)
    (ho : Outgoing P) (hi : Incoming Q) (hw : t*k ≤ 1/1000000) (hx : t < x) :
    P.D Q x ≤ 45 := by
  rw [P.D_eq Q ht hk,Complex.normSq_eq_norm_sq]
  have hl := h.W_lower ht hk hg ho hi hw hx
  refine (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (3/20)^2)
    (pow_le_pow_left₀ (by norm_num) hl 2)).trans (by norm_num)

end HawkingRadiation.WaveCert.ColdSpeed
