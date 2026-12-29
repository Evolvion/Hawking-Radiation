import HawkingRadiation.DensityOptical

/-! # Kernel estimates and pointwise control of the density deficit -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density
open Throat

variable {x z s m : ℝ}

private theorem geometric (hx : 0 < x) :
    let a := 1/(exp x - 1)
    a ≤ 1/x ∧ a ≤ 4/x^2 ∧ a ≤ 27/x^3 := by
  have hh : 0 < exp x - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have he (n : ℕ) (hn : 0 < (n : ℝ)) : (x/(n:ℝ)+1)^n ≤ exp x := by
    have h := pow_le_pow_left₀ (by positivity) (add_one_le_exp (x/(n:ℝ))) n
    rwa [← Real.exp_nat_mul, mul_div_cancel₀ _ hn.ne'] at h
  dsimp only
  refine ⟨div_le_div_of_nonneg_left (by norm_num) hx (by linarith [add_one_le_exp x]), ?_, ?_⟩
  · rw [div_le_div_iff₀ hh (by positivity)]
    have h := he 2 (by norm_num)
    norm_num at h
    linarith
  · rw [div_le_div_iff₀ hh (by positivity)]
    have h := he 3 (by norm_num)
    norm_num at h
    nlinarith

theorem W_pos (hx : 0 < x) : 0 < W x := by
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*x by positivity))
  unfold W
  positivity

theorem W_upper (hx : 0 < x) : W x ≤ 5/x^2 := by
  let z := 4*π*x
  let a := 1/(exp z-1)
  have hz : 0 < z := by unfold z; positivity
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have ha : 0 < a := by unfold a; positivity
  have he : W x = (4*π)^2*(a+a^2) := by
    change (4*π)^2 * exp z / (exp z-1)^2 = _
    unfold a
    field_simp
    ring
  obtain ⟨h₁,h₂,_⟩ := geometric hz
  have h : a+a^2 ≤ 5/z^2 := by
    have h₃ := pow_le_pow_left₀ ha.le h₁ 2
    rw [div_pow 1 z,one_pow] at h₃
    exact (add_le_add h₂ h₃).trans (by rw [← add_div]; norm_num)
  rw [he]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  unfold z
  field_simp; exact le_rfl

theorem dW (hx : 0 < x) : ∃ d, HasDerivAt W d x ∧ 0 ≤ -d ∧ -d ≤ 41/x^3 := by
  let z := 4*π*x
  let a := 1/(exp z-1)
  have hz : 0 < z := by unfold z; positivity
  have hh := sub_pos.mpr (one_lt_exp_iff.mpr hz)
  have ha : 0 < a := by unfold a; positivity
  refine ⟨-((4*π)^3*(a+3*a^2+2*a^3)),?_,?_,?_⟩
  · have hh' := (((hasDerivAt_id' x).const_mul (4*π)).exp)
    apply ((hh'.const_mul ((4*π)^2)).fun_div ((hh'.sub_const 1).fun_pow 2)
      (pow_ne_zero _ hh.ne')).congr_deriv
    unfold a z at *
    field_simp
    ring
  · rw [neg_neg]; positivity
  rw [neg_neg]
  obtain ⟨h₁,h₂,h₃⟩ := geometric hz
  have h : a+3*a^2+2*a^3 ≤ 41/z^3 := by
    have h₄ : a^2 ≤ 4/z^3 := by
      rw [sq]
      exact (mul_le_mul h₁ h₂ ha.le (by positivity)).trans (by field_simp; exact le_rfl)
    have h₅ := pow_le_pow_left₀ ha.le h₁ 3
    rw [div_pow 1 z,one_pow] at h₅
    exact (add_le_add (add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ (by norm_num : (0:ℝ) ≤ 3)))
      (mul_le_mul_of_nonneg_left h₅ (by norm_num : (0:ℝ) ≤ 2))).trans (by
        field_simp; norm_num)
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (4*π)^3)).trans ?_
  unfold z
  field_simp; exact le_rfl

private theorem mvt {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ d, (W a - W b) = d * (b-a) ∧ 0 ≤ d ∧ d ≤ 41/a^3 := by
  obtain ⟨x,hx,h⟩ := exists_deriv_eq_slope W hab
    (fun z hz => (dW (ha.trans_le hz.1)).choose_spec.1.continuousAt.continuousWithinAt)
    (fun z hz => (dW (ha.trans hz.1)).choose_spec.1.differentiableAt.differentiableWithinAt)
  obtain ⟨d,hd,h₀,h₁⟩ := dW (ha.trans hx.1)
  rw [hd.deriv,eq_div_iff (sub_pos.mpr hab).ne'] at h
  exact ⟨-d,by linarith only [h],h₀,h₁.trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ ha.le hx.1.le 3))⟩

theorem W_diff (hx : 0 < x) (hz : 0 < z) {B : ℝ} (hB : 0 ≤ B)
    (h : x-z ≤ B) : W z - W x ≤ 41/z^3 * B := by
  rcases lt_trichotomy x z with hxz|hxz|hxz
  · obtain ⟨d,hd,h₀,_⟩ := mvt hx hxz
    exact (show W z - W x ≤ 0 by linarith only [hd,mul_nonneg h₀ (sub_nonneg.mpr hxz.le)]).trans (by positivity)
  · rw [hxz,sub_self]; positivity
  obtain ⟨d,hd,_,h₁⟩ := mvt hz hxz
  rw [hd]
  exact mul_le_mul h₁ h (sub_nonneg.mpr hxz.le) (by positivity)

def constant (a m : ℝ) := (5/m^2+41/m^3)/a

theorem constant_pos {a : ℝ} (ha : 0 < a) (hm : 0 < m) : 0 < constant a m := by
  unfold constant
  positivity

private theorem density_bound {a A α t γ B p q : ℝ}
    (ht : 0 < t) (ha : 0 < a) (hα : a ≤ α) (hA : 0 < A) (hA' : A ≤ α)
    (hm : 0 < m) (hs : 0 < s) (hx : 0 < x) (hz : m*s ≤ z) (hp : p ∈ Icc (1/2) 1)
    (hq : q-p ≤ γ*t) (hg : 0 ≤ γ) (hB : 0 ≤ B) (hd : x-z ≤ t*B) :
    max (t*W z*q/α - t*W x*p/A) 0 ≤ constant a m*t^2*(γ/s^2+B/s^3) := by
  have hz' := (mul_pos hm hs).trans_le hz
  have hp' : 0 ≤ p := by linarith [hp.1]
  have hw := W_pos hx
  have hv := W_pos hz'
  have hc := constant_pos ha hm
  have hα' := ha.trans_le hα
  have h₁ : W z ≤ 5/(m*s)^2 := (W_upper hz').trans
    (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hz 2))
  have h₂ : W z - W x ≤ 41/(m*s)^3 * (t*B) := (W_diff hx hz' (by positivity) hd).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_left₀ (by positivity) hz 3)) (by positivity))
  have h₃ : W z*q-W x*p ≤ 5/(m*s)^2*(γ*t) + 41/(m*s)^3*(t*B) := by
    have hh := (mul_le_mul_of_nonneg_left hq hv.le).trans (mul_le_mul_of_nonneg_right h₁
      (by positivity))
    have hj := (mul_le_mul_of_nonneg_right h₂ hp').trans
      (mul_le_of_le_one_right (by positivity) hp.2)
    linarith only [hh,hj]
  apply max_le _ (by positivity)
  calc t*W z*q/α - t*W x*p/A
    _ ≤ t*W z*q/α - t*W x*p/α :=
      sub_le_sub_left (div_le_div_of_nonneg_left (by positivity) hA hA') _
    _ = t/α*(W z*q-W x*p) := by ring
    _ ≤ t/α*(5/(m*s)^2*(γ*t) + 41/(m*s)^3*(t*B)) :=
      mul_le_mul_of_nonneg_left h₃ (by positivity)
    _ ≤ t/a*(5/(m*s)^2*(γ*t) + 41/(m*s)^3*(t*B)) :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht.le ha hα) (by positivity)
    _ ≤ _ := by
      unfold constant
      field_simp
      linarith only [mul_nonneg hm.le hB, mul_nonneg hg (le_of_lt hs)]

/-- Closed form of the pointwise envelope before integration. -/
def bound (δ C D s : ℝ) :=
  weight s * (δ/s^3 + C/s^2 + D*√s/s^3)

theorem core_weight_nonneg (s : ℝ) : 0 ≤ weight s := le_min (by norm_num) (sq_nonneg s)

theorem core_pointwise {e f : Exterior} {t u v a ε M γ δ : ℝ} {r R : ℝ → ℝ}
    (h : Core e t u r) (g : Core f t v R) (hf : Charged f)
    (ha : 0 < a) (ha' : a ≤ alpha e)
    (hM : 2 ≤ M) (h₀ : y e (101/100) ≤ M*u)
    (hm : 0 < m) (hm' : m ≤ 1/2) (hm₀ : m*v ≤ y f (101/100))
    (hε : 0 < ε) (hε' : ε*t ≤ 1)
    (hg : 0 ≤ γ) (hj : ∀ x ≥ 1, |jac r x - jac R x| ≤ γ*t)
    (hδ : 0 ≤ δ) (hd : y e (101/100)-u - (y f (101/100)-v) ≤ δ*t)
    (hs : max u v ≤ s) :
    weight s * max (alpha f / alpha e * speed f t R s - speed e t r s) 0 ≤
      constant a m*t^2 * bound δ (63*ε+2*γ)
        (√M*fund e t (1+63*ε*t) (1+ε*t) (101/100)) s := by
  obtain ⟨hu,hv⟩ := max_le_iff.mp hs
  have ht := h.pos
  have hs' := h.start.1.trans_le hu
  have hM' : 0 < M := by linarith
  have hr := h.region s hu
  have hR := g.region s hv
  have hb : 1 < 1+ε*t := by linarith [mul_pos hε ht]
  have hc : (1+ε*t)^6 ≤ 1+63*ε*t :=
    (pow_six hb.le (by linarith)).trans (by linarith)
  let F := fund e t (1+63*ε*t) (1+ε*t) (101/100)
  have hF : 0 ≤ F := fund_nonneg _ _ hb hc (by norm_num)
  let B := δ + (63*ε+γ)*s + √M*F*√s
  have hB : 0 ≤ B := by unfold B; positivity
  have hw : y e (r s) - y f (R s) ≤ t*B := by
    refine (shift h g hf hM h₀ hb hc hg (fun x hx => (abs_le.mp (hj x hx)).2)
      hd hu hv).trans ?_
    rw [sqrt_mul hM'.le]
    unfold B F
    exact le_of_eq (by ring)
  have hj' : jac R s - jac r s ≤ γ*t := by
    rcases le_total s 1 with h₁|h₁
    · simp only [jac,ite_eq_left h₁,sub_self]; positivity
    rw [← neg_sub]
    exact neg_le.mpr (abs_le.mp (hj s h₁)).1
  have hh := density_bound ht ha ha' (e.A_pos hr.1.le)
    (e.lapse_mono hr.1.le (show (1:ℝ) ≤ 101/100 by norm_num) hr.2) hm hs'
    (y_pos e hr.1) (g.y_lower hf hm' hm₀ hv) (h.jac_bounds hu) hj' hg hB hw
  rw [h.speed_eq hu,g.speed_eq hv,hf.lapse _ hR,
    show alpha f / alpha e * (t * W (y f (R s)) * jac R s / alpha f) =
      t * W (y f (R s)) * jac R s / alpha e by
        have := alpha_pos f; field_simp]
  apply (mul_le_mul_of_nonneg_left hh (core_weight_nonneg s)).trans
  unfold bound B F
  apply le_of_eq
  field_simp
  ring

end HawkingRadiation.Density
