import HawkingRadiation.Optimum

/-! # A rational enclosure of the calibration integral

One support, λ = 601/1000, suffices to bound the minimum from both
sides. A cubic trial radius and a quartic approximation to the support
integrand are checked on the full charge interval. The verification
uses exact polynomial inequalities in the nonnegative Bernstein basis.
All decimals in these certificates denote rational numbers.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Enclosure

open Support

def L : ℝ := 601 / 1000

theorem mem : L ∈ Icc (59/100 : ℝ) (63/100) := by norm_num [L]

private def trial (u : ℝ) := 2.7962 - 0.3812*u - 0.0373*u^2 - 0.0323*u^3

private def approxK (u : ℝ) :=
  0.1151513 + 0.0192682*u + 0.0052068*u^2 + 0.0003314*u^3 + 0.0014998*u^4

/-- Value, first derivative and quadratic remainder of the cubic
x (P D − N + L), expanded at the trial radius. -/
private def bias (u : ℝ) :=
  approxK u * (4*(trial u)^3 - (5+u)*(trial u)^2 + 3*u*trial u - u^2/2)
  - 2*(trial u)^2 + 3.601*trial u - u

private def tilt (u : ℝ) :=
  approxK u * (12*(trial u)^2 - 2*(5+u)*trial u + 3*u) - 4*trial u + 3.601

private def curvature (u x : ℝ) :=
  approxK u * (4*(x+2*trial u) - (5+u)) - 2

set_option maxHeartbeats 1800000 in
private theorem bias_small {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |bias u| ≤ 0.00016 := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  have b0 : 0 ≤ (1-u)^13 := by positivity
  have b1 : 0 ≤ u * (1-u)^12 := by positivity
  have b2 : 0 ≤ u^2 * (1-u)^11 := by positivity
  have b3 : 0 ≤ u^3 * (1-u)^10 := by positivity
  have b4 : 0 ≤ u^4 * (1-u)^9 := by positivity
  have b5 : 0 ≤ u^5 * (1-u)^8 := by positivity
  have b6 : 0 ≤ u^6 * (1-u)^7 := by positivity
  have b7 : 0 ≤ u^7 * (1-u)^6 := by positivity
  have b8 : 0 ≤ u^8 * (1-u)^5 := by positivity
  have b9 : 0 ≤ u^9 * (1-u)^4 := by positivity
  have b10 : 0 ≤ u^10 * (1-u)^3 := by positivity
  have b11 : 0 ≤ u^11 * (1-u)^2 := by positivity
  have b12 : 0 ≤ u^12 * (1-u) := by positivity
  have b13 : 0 ≤ u^13 := by positivity
  rw [abs_le]
  unfold bias trial approxK
  constructor <;> linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13]

set_option maxHeartbeats 1800000 in
private theorem tilt_small {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    |tilt u| ≤ 0.0008 := by
  have h₀ := hu.1
  have h₁ := sub_nonneg.mpr hu.2
  have b0 : 0 ≤ (1-u)^10 := by positivity
  have b1 : 0 ≤ u * (1-u)^9 := by positivity
  have b2 : 0 ≤ u^2 * (1-u)^8 := by positivity
  have b3 : 0 ≤ u^3 * (1-u)^7 := by positivity
  have b4 : 0 ≤ u^4 * (1-u)^6 := by positivity
  have b5 : 0 ≤ u^5 * (1-u)^5 := by positivity
  have b6 : 0 ≤ u^6 * (1-u)^4 := by positivity
  have b7 : 0 ≤ u^7 * (1-u)^3 := by positivity
  have b8 : 0 ≤ u^8 * (1-u)^2 := by positivity
  have b9 : 0 ≤ u^9 * (1-u) := by positivity
  have b10 : 0 ≤ u^10 := by positivity
  rw [abs_le]
  unfold tilt trial approxK
  constructor <;> linarith only [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10]


private theorem trial_lower {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : 23/10 ≤ trial u := by
  unfold trial
  linarith [hu.2, pow_le_one₀ hu.1 hu.2 (n := 2), pow_le_one₀ hu.1 hu.2 (n := 3)]

private theorem curvature_lower {u x : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hx : 23/10 ≤ x) :
    0.4 ≤ curvature u x := by
  have hp : 0.115 ≤ approxK u := by
    have hu₀ := hu.1
    unfold approxK
    linarith [sq_nonneg u, pow_nonneg hu₀ 3, pow_nonneg hu₀ 4]
  have h : 21.6 ≤ 4*(x+2*trial u) - (5+u) := by linarith [trial_lower hu, hu.2]
  unfold curvature
  linarith [mul_le_mul hp h (by norm_num) (by linarith)]

private theorem expand {x : ℝ} (hx : 0 < x) (c : ℝ) :
    x * (approxK (4*c) * D x c - N x c + L) =
      bias (4*c) + tilt (4*c)*(x-trial (4*c)) + curvature (4*c) x * (x-trial (4*c))^2 := by
  unfold bias tilt curvature D N L
  field_simp
  ring

private theorem remainder {u x : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hx : 23/10 ≤ x) :
    -0.000161 ≤ bias u + tilt u*(x-trial u) + curvature u x * (x-trial u)^2 := by
  have hb := (abs_le.mp (bias_small hu)).1
  have ht := pow_le_pow_left₀ (abs_nonneg _) (tilt_small hu) 2
  rw [sq_abs] at ht
  have hr := mul_le_mul_of_nonneg_right (curvature_lower hu hx) (sq_nonneg (x-trial u))
  linarith only [hb, ht, hr, sq_nonneg (tilt u + 0.8*(x-trial u))]

private theorem large {x c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/4)) (hx : 23/10 ≤ x) :
    22 ≤ x * D x c := by
  linarith [mul_le_mul hx (D_lower hc hx) (by norm_num) (by linarith)]

private theorem integrand {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/4)) :
    approxK (4*c) - 0.000008 ≤ kappa L c ∧ kappa L c ≤ approxK (4*c) + 0.000008 := by
  have hu : 4*c ∈ Icc (0:ℝ) 1 := ⟨by linarith [hc.1], by linarith [hc.2]⟩
  constructor
  · have hx := trial_lower hu
    have hx₀ : 0 < trial (4*c) := by linarith
    have hl := large hc hx
    have he := expand hx₀ c
    rw [sub_self, mul_zero, zero_pow (by norm_num), mul_zero, add_zero, add_zero] at he
    have hs := mul_le_mul_of_nonneg_left (supporting mem hc
      (show 1/2 ≤ trial (4*c) by linarith)) hx₀.le
    apply le_of_mul_le_mul_right _ (show 0 < trial (4*c) * D (trial (4*c)) c by linarith)
    linarith only [hs, he, hl, (abs_le.mp (bias_small hu)).2]
  · have hx := (X_mem mem hc).1.le
    have hx₀ : 0 < X L c := by linarith
    have hl := large hc hx
    have he := (expand hx₀ c).trans_ge (remainder hu hx)
    have hs := congrArg (fun y => X L c * y) (kappa_mul_D mem hc)
    apply le_of_mul_le_mul_right _ (show 0 < X L c * D (X L c) c by linarith)
    linarith only [he, hs, hl]


private theorem approximate_integral (b : ℝ) :
    (∫ c in (0:ℝ)..1/4, approxK (4*c) + b) = 0.0317259525 + b/4 := by
  let F (c : ℝ) := (0.1151513+b)*c + 0.0192682*4*c^2/2 +
    0.0052068*4^2*c^3/3 + 0.0003314*4^3*c^4/4 + 0.0014998*4^4*c^5/5
  have hd (c : ℝ) : HasDerivAt F (approxK (4*c) + b) c := by
    have hc := hasDerivAt_id' c
    apply (((((hc.const_mul (0.1151513+b)).fun_add
      (((hc.fun_pow 2).const_mul (0.0192682*4)).div_const 2)).fun_add
      (((hc.fun_pow 3).const_mul (0.0052068*4^2)).div_const 3)).fun_add
      (((hc.fun_pow 4).const_mul (0.0003314*4^3)).div_const 4)).fun_add
      (((hc.fun_pow 5).const_mul (0.0014998*4^4)).div_const 5)).congr_deriv
    norm_num
    unfold approxK
    ring
  have hi : Continuous (fun c => approxK (4*c) + b) := by unfold approxK; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun c _ => hd c) (hi.intervalIntegrable _ _)]
  unfold F
  ring

theorem K_enclosed : K L (1/4) ∈ Icc (0.0317239 : ℝ) 0.031728 := by
  have hp : (0:ℝ) ≤ 1/4 := by norm_num
  have h (b : ℝ) : Continuous (fun c => approxK (4*c) + b) := by unfold approxK; fun_prop
  have hi := (continuous_K_integrand mem).intervalIntegrable 0 (1/4) (μ := volume)
  unfold K
  constructor
  · have hlo := intervalIntegral.integral_mono_on hp
      ((h (-0.000008)).intervalIntegrable _ _) hi
      (fun c hc => by rw [charge_eq hc]; exact (integrand hc).1)
    rw [approximate_integral] at hlo
    exact le_trans (by norm_num) hlo
  · have hhi := intervalIntegral.integral_mono_on hp hi
      ((h 0.000008).intervalIntegrable _ _)
      (fun c hc => by rw [charge_eq hc]; exact (integrand hc).2)
    rw [approximate_integral] at hhi
    exact hhi.trans (by norm_num)

/-- An affine ceiling on the root gives the lower bound on G. -/
private theorem affine_floor {c : ℝ} (hc : c ∈ Icc (0:ℝ) (1/4)) :
    0.057 + 0.084*c ≤ 1 / D (X L c) c := by
  let y := 2.8 - 1.5*c
  have hc₀ := hc.1
  have hc₁ := sub_nonneg.mpr hc.2
  have hy : 23/10 ≤ y := by unfold y; linarith [hc.2]
  have hy₀ : 0 < y := by linarith
  have hr : R L y c ≤ 0 := by
    have b₀ : 0 ≤ (1/4-c)^4 := by positivity
    have b₁ : 0 ≤ c*(1/4-c)^3 := by positivity
    have b₂ : 0 ≤ c^2*(1/4-c)^2 := by positivity
    have b₃ : 0 ≤ c^3*(1/4-c) := by positivity
    have b₄ : 0 ≤ c^4 := by positivity
    unfold R L
    field_simp
    unfold y
    linarith only [b₀,b₁,b₂,b₃,b₄]
  have hd : (0.057 + 0.084*c)*(4*y^2 - (5+4*c)*y + 12*c) ≤ 1 := by
    have b₀ : 0 ≤ (1/4-c)^3 := by positivity
    have b₁ : 0 ≤ c*(1/4-c)^2 := by positivity
    have b₂ : 0 ≤ c^2*(1/4-c) := by positivity
    have b₃ : 0 ≤ c^3 := by positivity
    unfold y
    linarith only [b₀,b₁,b₂,b₃]
  have hx := (X_mem mem hc).1
  have he : X L c ≤ y := by
    by_contra! h
    have hb := R_antitone mem hc (mem_Ici.mpr hy) (mem_Ici.mpr hx.le) h
    exact hb.not_ge (hr.trans_eq (R_X mem hc).symm)
  have hD : D (X L c) c ≤ 4*y^2 - (5+4*c)*y + 12*c := by
    have hx₀ : 0 < X L c := by linarith
    have hh := mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ 4*y+4*X L c-(5+4*c) by linarith [hc.2])
    unfold D
    linarith only [hh, show 0 ≤ 8*c^2/X L c by positivity]
  exact (le_div_iff₀ (D_X_pos mem hc)).mpr
    ((mul_le_mul_of_nonneg_left hD (by positivity)).trans hd)

theorem G_lower : 0.016875 ≤ G L (1/4) := by
  have hh : Continuous (fun c : ℝ => 0.057 + 0.084*c) := by fun_prop
  have hi := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1/4 by norm_num)
    (hh.intervalIntegrable _ _ (μ := volume)) ((continuous_G_integrand mem).intervalIntegrable _ _)
    (fun c hc => by rw [charge_eq hc]; exact affine_floor hc)
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun x : ℝ => 0.084*x) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    smul_eq_mul] at hi
  exact le_trans (by norm_num) hi

end HawkingRadiation.Enclosure
