import HawkingRadiation.FiniteLayerFixedIntegral

/-! # The invariant charge interval

The lower barrier for H comes from the explicit integral of 1 − 1/r².
The charge source is estimated only where the lapse can change.
-/

open Filter Set Real MeasureTheory
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data.Fixed

variable {p : Data} {B : ℝ → ℝ} {r : ℝ}

def inBox (p : Data) (B : ℝ → ℝ) :=
  ∀ x ∈ Icc 1 p.R, B x ∈ Icc (0:ℝ) (99/100)

def factor (p : Data) := 5*p.R*(p.R-1)/p.a^2

theorem factor_nonneg (p : Data) : 0 ≤ factor p :=
  div_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.R_pos.le)
    (sub_nonneg.mpr p.R_gt.le)) (sq_nonneg _)

theorem mass_range (hb : inBox p B) (hr : r ∈ Icc 1 p.R) :
    massSource p B r ∈ Icc (p.a^2*(1-1/r^2)) 1 := by
  have hs : 1 ≤ r^2 := one_le_pow₀ hr.1
  have h₁ : B r/r^2 ≤ 1/r^2 :=
    div_le_div_of_nonneg_right ((hb r hr).2.trans (by norm_num)) (sq_nonneg _)
  have h₂ : 0 ≤ 1-1/r^2 := sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one hs |>.trans
    (by norm_num))
  have h₃ : 0 ≤ B r/r^2 := div_nonneg (hb r hr).1 (sq_nonneg _)
  have h₄ := pow_le_pow_left₀ p.apos.le (p.A_range r).1 2
  have h₅ := pow_le_one₀ (p.A_pos r).le (p.A_range r).2 (n := 2)
  exact ⟨mul_le_mul h₄ (sub_le_sub_left h₁ 1) h₂ (sq_nonneg _),
    (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self 1 h₃)).trans h₅⟩

theorem primitive (hr : 1 ≤ r) :
    (∫ x in (1:ℝ)..r, 1-1/x^2) = r+1/r-2 := by
  have hn (x : ℝ) (hx : x ∈ Icc 1 r) : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
  have hc : ContinuousOn (fun x : ℝ => 1-1/x^2) (Icc 1 r) := by
    fun_prop (disch := intro x hx; exact pow_ne_zero 2 (hn x hx))
  have hd (x : ℝ) (hx : x ∈ uIcc 1 r) :
      HasDerivAt (fun y : ℝ => y+1/y) (1-1/x^2) x := by
    rw [uIcc_of_le hr] at hx
    refine ((hasDerivAt_id' x).fun_add
      ((hasDerivAt_const x (1:ℝ)).fun_div (hasDerivAt_id' x) (hn x hx))).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable_of_Icc hr)]
  norm_num

theorem H_range (hc : Continuous B) (hb : inBox p B) (hr : r ∈ Icc 1 p.R) :
    0 ≤ p.H B r ∧ p.a^2*(r-2) ≤ p.H B r ∧ p.H B r ≤ (p.R-1)/p.a^2 := by
  have hp := zero_lt_one.trans_le hr.1
  have hn (x : ℝ) (hx : x ∈ Icc 1 r) : x ≠ 0 := (zero_lt_one.trans_le hx.1).ne'
  have hcont : ContinuousOn (fun x : ℝ => p.a^2*(1-1/x^2)) (Icc 1 r) := by
    fun_prop (disch := intro x hx; exact pow_ne_zero 2 (hn x hx))
  let N := ∫ x in (1:ℝ)..r, massSource p B x
  have hi := mass_int p hc hr.1
  have hm (x : ℝ) (hx : x ∈ Icc 1 r) := mass_range hb (Icc_subset_Icc_right hr.2 hx)
  have hl : p.a^2*(r+1/r-2) ≤ N := by
    rw [← primitive hr.1, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on hr.1 (hcont.intervalIntegrable_of_Icc hr.1)
      hi (fun x hx => (hm x hx).1)
  have hz : 0 ≤ N := by
    apply intervalIntegral.integral_nonneg hr.1
    intro x hx
    refine le_trans (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr ?_)) (hm x hx).1
    exact (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ hx.1)).trans (by norm_num)
  have hu : N ≤ p.R-1 := by
    refine (intervalIntegral.integral_mono_on hr.1 hi (intervalIntegrable_const (c := (1:ℝ)))
      (fun x hx => (hm x hx).2)).trans ?_
    rw [intervalIntegral.integral_const,smul_eq_mul,mul_one]
    exact sub_le_sub_right hr.2 1
  have hd := sq_pos_of_pos (p.A_pos r)
  have hh : N ≤ p.H B r := le_div_iff₀ hd |>.mpr
    (mul_le_of_le_one_right hz (pow_le_one₀ (p.A_pos r).le (p.A_range r).2))
  refine ⟨hz.trans hh, le_trans ?_ (hl.trans hh), ?_⟩
  · exact mul_le_mul_of_nonneg_left (sub_le_sub_right (le_add_of_nonneg_right
      (one_div_nonneg.mpr hp.le)) 2) (sq_nonneg _)
  exact div_le_div₀ (sub_nonneg.mpr p.R_gt.le) hu (sq_pos_of_pos p.apos)
    (pow_le_pow_left₀ p.apos.le (p.A_range r).1 2)

theorem charge_range (hc : Continuous B) (hb : inBox p B) (hr : r ∈ Icc 1 p.R) :
    chargeSource p B r ∈ Icc (-factor p * deriv p.A r) (p.M * deriv p.A r) := by
  rcases lt_or_ge r p.lo with h|h
  · rw [chargeSource,p.dA_left h]
    simp
  have hp := zero_lt_one.trans_le hr.1
  obtain ⟨hl,hm,hu⟩ := H_range hc hb hr
  have ht : 5*r*p.H B r ≤ factor p := by
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hr.2 (by norm_num : (0:ℝ) ≤ 5))
      hu hl (by have := p.R_pos; positivity)).trans_eq ?_
    unfold factor
    ring
  exact ⟨mul_le_mul_of_nonneg_right (by linarith only [ht,sq_nonneg r]) (p.dA_nonneg r),
    mul_le_mul_of_nonneg_right (p.cap r ⟨h,hr.2⟩ _ hl hm) (p.dA_nonneg r)⟩

theorem integral_A (p : Data) (r : ℝ) :
    (∫ x in (1:ℝ)..r, deriv p.A x) = p.A r-p.a := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => p.dA x) (p.deriv_smooth.continuous.intervalIntegrable _ _),p.A_one]

theorem update_range (hc : Continuous B) (hb : inBox p B) (hr : r ∈ Icc 1 p.R) :
    p.update B r ∈ Icc (0:ℝ) (99/100) := by
  have hA := p.deriv_smooth.continuous.intervalIntegrable (μ := volume) 1 r
  have hi := charge_int p hc hr.1
  have hh (x : ℝ) (hx : x ∈ Icc 1 r) := charge_range hc hb (Icc_subset_Icc_right hr.2 hx)
  have hl := intervalIntegral.integral_mono_on hr.1 (hA.const_mul (-factor p)) hi
    (fun x hx => (hh x hx).1)
  have hu := intervalIntegral.integral_mono_on hr.1 hi (hA.const_mul p.M)
    (fun x hx => (hh x hx).2)
  rw [intervalIntegral.integral_const_mul,integral_A] at hl hu
  have hd := sub_le_sub_right (p.A_range r).2 p.a
  have hl' := (mul_le_mul_of_nonpos_left hd (neg_nonpos.mpr (factor_nonneg p))).trans hl
  have hu' := hu.trans (mul_le_mul_of_nonneg_left hd p.Mn)
  have hx : 0 < p.a*p.q - factor p*(1-p.a) := p.lower
  change (p.a*p.q + ∫ x in (1:ℝ)..r, chargeSource p B x) / p.A r ∈ Icc (0:ℝ) (99/100)
  refine ⟨div_nonneg (by linarith only [hl',hx]) (p.A_pos r).le,?_⟩
  rw [div_le_iff₀ (p.A_pos r)]
  linarith only [hu',p.upper,(p.A_range r).1]

end HawkingRadiation.FiniteLayer.Data.Fixed
