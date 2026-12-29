import HawkingRadiation.NearHorizonField

/-! # Positivity of the metric and the dominant energy condition -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.NearHorizon

variable {ε r s : ℝ}

theorem K_one (ε : ℝ) : K ε 1 = 0 := by simp [K,Freedom.Inner.quad]

theorem K_bounds (ε : ℝ) (hs : 1 ≤ s) (hr : s ≤ r) :
    K ε r - K ε s ∈ Icc (7/10*(r-s)) (r-s) := by
  have hc : ContinuousOn (K ε) (Ici 1) :=
    (Freedom.Inner.smooth_quad (smooth_source ε)).continuousOn.mono
      (Ici_subset_Ioi.mpr zero_lt_one)
  have hlo : MonotoneOn (fun x => K ε x - 7/10*x) (Ici 1) := by
    refine monotone_from_horizon (hc.sub (continuousOn_const.mul continuousOn_id)) ?_
    intro x hx
    refine ⟨_,(dK ε (zero_lt_one.trans hx)).fun_sub
      ((hasDerivAt_id' x).const_mul (7/10)),?_⟩
    linarith only [(source_range ε hx.le).1]
  have hhi : MonotoneOn (fun x => x - K ε x) (Ici 1) := by
    refine monotone_from_horizon (continuousOn_id.sub hc) ?_
    intro x hx
    exact ⟨_,(hasDerivAt_id' x).fun_sub (dK ε (zero_lt_one.trans hx)),
      sub_nonneg.mpr (source_range ε hx.le).2⟩
  have h₁ := hlo hs (hs.trans hr) hr
  have h₂ := hhi hs (hs.trans hr) hr
  dsimp only at h₁ h₂
  constructor <;> linarith

theorem K_core (hε : 0 < ε) (hr : r ∈ Icc (1:ℝ) R) :
    K ε r = a^2*((r-1)*(1-q/r)) := by
  let G (x : ℝ) := a^2*(x+q/x)
  have hi : IntervalIntegrable (source ε) volume 1 r :=
    ((smooth_source ε).continuousOn.mono
      (show uIcc (1:ℝ) r ⊆ Ioi 0 by rw [uIcc_of_le hr.1]; exact
        fun _ hx => zero_lt_one.trans_le hx.1)).intervalIntegrable
  have hd : ∀ x ∈ uIcc (1:ℝ) r, HasDerivAt G (source ε x) x := by
    rw [uIcc_of_le hr.1]
    intro x hx
    have hp := zero_lt_one.trans_le hx.1
    refine (((hasDerivAt_id' x).fun_add
      ((hasDerivAt_const _ q).fun_div (hasDerivAt_id' x) hp.ne')).const_mul
        (a^2)).congr_deriv ?_
    rw [source,W,A_core hε (hx.2.trans hr.2),charge_left]
    field_simp
    ring
  have he : K ε r = G r-G 1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  rw [he]
  dsimp only [G]
  have hp := zero_lt_one.trans_le hr.1
  field_simp
  ring

theorem K_at_R (hε : 0 < ε) : K ε R = C :=
  K_core hε ⟨R_gt.le,le_rfl⟩

theorem H_pos (ε : ℝ) (hr : 1 < r) : 0 < H ε r := by
  have hh := (K_bounds ε le_rfl hr.le).1
  rw [K_one,sub_zero] at hh
  exact div_pos (lt_of_lt_of_le (by linarith : 0 < 7/10*(r-1)) hh)
    (sq_pos_of_pos (A_pos ε r))

theorem f_pos (ε : ℝ) (hr : 1 < r) : 0 < f ε r :=
  div_pos (H_pos ε hr) (zero_lt_one.trans hr)

theorem N_range (hε : 0 < ε) (hr : R ≤ r) : N ε r ∈ Icc (0:ℝ) (5*r*H ε r) := by
  have hl := (K_bounds ε R_gt.le hr).1
  rw [K_at_R hε] at hl
  have hp := A_pos ε r
  have hz : 0 < 5*R*C/(A ε r)^2 := by have := R_pos; have := C_pos; positivity
  have hk : 7/10*(r-R) ≤ H ε r-C/(A ε r)^2 := by
    rw [H,← sub_div]
    refine hl.trans (le_div_iff₀ (sq_pos_of_pos hp) |>.mpr
      (mul_le_of_le_one_right ?_ (pow_le_one₀ hp.le (A_range ε r).2)))
    linarith only [hl,hr]
  have hh : 0 < C/(A ε r)^2 := div_pos C_pos (sq_pos_of_pos hp)
  have h₁ := mul_le_mul_of_nonneg_left hk (R_pos.le.trans hr)
  have h₂ := mul_le_mul_of_nonneg_right hr hh.le
  rw [N,show 5*R*C/(A ε r)^2 = 5*R*(C/(A ε r)^2) by ring]
  constructor
  · linarith only [h₁,h₂,sq_nonneg (r-R),mul_nonneg R_pos.le (sub_nonneg.mpr hr)]
  · linarith only [hz,pow_le_pow_left₀ R_pos.le hr 2,
      show 5*R*C/(A ε r)^2 = 5*R*(C/(A ε r)^2) by ring]

theorem dec (hε : 0 < ε) (hr : 1 ≤ r) :
    |P ε r| ≤ E ε r ∧ |S ε r| ≤ E ε r := by
  have hp := zero_lt_one.trans_le hr
  have hq : 0 ≤ Q ε r := div_nonneg (W_range ε r).1 (sq_nonneg _)
  rw [P,S,E,abs_le,abs_le]
  rcases lt_or_ge r R with hx|hx
  · simp only [u_core hε hx,mul_zero,zero_div]
    constructor <;> constructor <;> linarith
  have hN := N_range hε hx
  have hu := u_nonneg hε r
  have hv := mul_nonneg (H_pos ε (R_gt.trans_le hx)).le hu
  have hd := div_nonneg (mul_nonneg hN.1 hu) (by positivity : 0 ≤ 4*r)
  have hk : N ε r*u ε r/(4*r) ≤ 5/4*(H ε r*u ε r) :=
    (div_le_iff₀ (by positivity : 0 < 4*r)).mpr
      ((mul_le_mul_of_nonneg_right hN.2 hu).trans_eq (by ring))
  constructor <;> constructor <;> linarith only [hq,hv,hd,hk]

end HawkingRadiation.NearHorizon
