import HawkingRadiation.FreedomCoreFit

/-! # Field equations and energy conditions of the inner layer -/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom
open HawkingRadiation.Freedom.Inner

variable {δ γ ε r : ℝ}

namespace LayerData

variable (h : LayerData δ γ ε)
include h

theorem smooth :
    ContDiffOn ℝ ∞ (f δ γ ε) (Ioi 0) ∧ ContDiffOn ℝ ∞ (E δ γ ε) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (P δ γ ε) (Ioi 0) ∧ ContDiffOn ℝ ∞ (S δ γ ε) (Ioi 0) := by
  have ha := (smooth_A δ γ).contDiffOn (s := Ioi 0)
  have hd := (contDiff_infty_iff_deriv.mp (smooth_A δ γ)).2
  have hu : ContDiffOn ℝ ∞ (U δ γ) (Ioi 0) :=
    (contDiffOn_id.mul hd.contDiffOn).div ha (fun _ _ => (h.A_pos _).ne')
  have hf : ContDiffOn ℝ ∞ (f δ γ ε) (Ioi 0) :=
    (smooth_F δ γ ε).div (ha.pow 2) (fun _ _ => (sq_pos_of_pos (h.A_pos _)).ne')
  have hq : ContDiffOn ℝ ∞ (Q δ γ ε) (Ioi 0) :=
    contDiffOn_const.sub ((smooth_Z δ γ ε).div ha (fun _ _ => (h.A_pos _).ne'))
  exact ⟨hf,(hq.div_const 2).add (hf.mul hu),hq.neg.div_const 2,
    (hq.div_const 2).sub ((hf.mul hu).div_const 4)⟩

theorem f_pos (hr : 1 < r) : 0 < f δ γ ε r :=
  div_pos (h.F_pos hr) (sq_pos_of_pos (h.A_pos r))

theorem dec (hr : 1 ≤ r) : |P δ γ ε r| ≤ E δ γ ε r ∧ |S δ γ ε r| ≤ E δ γ ε r := by
  have hq : 0 ≤ Q δ γ ε r :=
    sub_nonneg.mpr ((div_le_one (h.A_pos r)).mpr (h.Z_bounds hr).2)
  have hf : 0 ≤ f δ γ ε r := by
    rcases hr.eq_or_lt with rfl|hr
    · simp [f,F_left]
    exact (h.f_pos hr).le
  have hu := mul_nonneg hf (h.U_nonneg (zero_le_one.trans hr))
  rw [P,S,E,abs_le,abs_le]
  constructor <;> constructor <;> linarith only [hq,hu]

theorem control (hr : 1 < r) : (E δ γ ε r+P δ γ ε r)/f δ γ ε r = U δ γ r := by
  rw [div_eq_iff (h.f_pos hr).ne',E,P]
  ring

theorem metric_deriv (hr : 1 < r) :
    HasDerivAt (f δ γ ε) ((1-f δ γ ε r-2*E δ γ ε r)/r) r := by
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  refine ((dF δ γ ε hp).fun_div ((dA δ γ r).fun_pow 2) (sq_pos_of_pos ha).ne').congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one,E,Q,f,U]
  field_simp
  ring

theorem lapse_deriv (hr : 1 < r) (C : ℝ) :
    HasDerivAt (fun s => C*A δ γ s)
      (C*A δ γ r*((E δ γ ε r+P δ γ ε r)/f δ γ ε r)/r) r := by
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  refine ((dA δ γ r).const_mul C).congr_deriv ?_
  rw [h.control hr,U]
  field_simp

theorem pressure_deriv (hr : 1 < r) :
    HasDerivAt (P δ γ ε)
      ((2*S δ γ ε r - ((E δ γ ε r+P δ γ ε r)/f δ γ ε r) *
        (1-f δ γ ε r + 2*P δ γ ε r)/2)/r) r := by
  have hp := zero_lt_one.trans hr
  have ha := h.A_pos r
  refine (((((dZ δ γ ε hp).fun_div (dA δ γ r) ha.ne').const_sub 1).neg).div_const
    2).congr_deriv ?_
  rw [h.control hr]
  unfold S P Q U
  field_simp
  ring

theorem increasing (hr : r ∈ Ioc 1 (join δ)) (C : ℝ) :
    ∃ d, HasDerivAt (fun s => C^2 * F δ γ ε s / s^2) d r ∧ 0 ≤ d := by
  have hp := zero_lt_one.trans hr.1
  have hd := h.range.1
  have he : 3*F δ γ ε r ≤ A δ γ r * Z δ γ ε r := by
    have hu := h.temp_bounds.1
    have hv := mul_le_mul (hu.trans (h.A_bounds r).1) (hu.trans (h.Z_bounds hr.1.le).1)
      (half_pos hd).le (h.A_pos r).le
    linarith only [hv,h.F_upper (Ioc_subset_Icc_self hr),
      mul_le_mul_of_nonneg_left (cube_small h.range) hd.le,sq_nonneg δ]
  refine ⟨_,((dF δ γ ε hp).const_mul (C^2)).fun_div
    ((hasDerivAt_id' r).fun_pow 2) (sq_pos_of_pos hp).ne',?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg C)]

end LayerData

namespace Fit

variable {R : ℝ} (h : Fit δ γ ε R)
include h

theorem overlap (hr : edge δ < r) :
    f δ γ ε r = Layer.RN δ (r/R) ∧ A δ γ r = 1 ∧
    Q δ γ ε r = (1-δ)/(r/R)^2 ∧ U δ γ r = 0 := by
  have hd := h.range.1
  have hp : 0 < edge δ := by unfold edge; positivity
  have hb := edge_lt hd
  have hu : r^2*(1-Z δ γ ε r) = R^2*(1-δ) := by
    refine Eq.trans (Transfer.constant_of_deriv (f := fun s => s^2*(1-Z δ γ ε s))
      (convex_Ioi (edge δ)) ?_ hr hb) h.charge
    intro s hs
    have hs' := hp.trans hs
    refine (((hasDerivAt_id' s).fun_pow 2).fun_mul
      ((dZ δ γ ε hs').const_sub 1)).congr_deriv ?_
    rw [A_right γ hd (mem_Ioi.mp hs).le]
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    field_simp
    ring
  have hv : r*(2-(Z δ γ ε r+F δ γ ε r)) = R*(2-δ) := by
    refine Eq.trans (Transfer.constant_of_deriv (f := fun s => s*(2-(Z δ γ ε s+F δ γ ε s)))
      (convex_Ioi (edge δ)) ?_ hr hb) h.mass
    intro s hs
    have hs' := hp.trans hs
    refine ((hasDerivAt_id' s).fun_mul
      (((dZ δ γ ε hs').fun_add (dF δ γ ε hs')).const_sub 2)).congr_deriv ?_
    rw [A_right γ hd (mem_Ioi.mp hs).le]
    field_simp
    ring
  have ha := A_right γ hd hr.le
  have hr₀ := hp.trans hr
  have hR := h.pos_radius
  refine ⟨?_,ha,?_,U_right γ hd hr⟩
  · rw [f,ha,one_pow,div_one,Layer.RN]
    field_simp
    linear_combination hu - r*hv
  · rw [Q,ha,div_one]
    field_simp
    linarith only [hu]

end Fit

end HawkingRadiation.Freedom
