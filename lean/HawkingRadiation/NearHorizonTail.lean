import HawkingRadiation.NearHorizonExterior
import HawkingRadiation.TransferTail

/-! # The right-hand scattering problem at the limiting jump

The outer charged speed is used only from R onwards. A positive C¹
continuation below R supplies a common domain for the two radial waves.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.NearHorizon

open Transfer

def cap (r : ℝ) := max (R-r) 0
def buffer (r : ℝ) := cap r ^ 2
def poly (r : ℝ) := r^2 - μ*r + ν + 5000*buffer r
def continuation (r : ℝ) := poly r / r^2

theorem dbuffer (r : ℝ) : HasDerivAt buffer (-2*cap r) r := by
  have hd (x : ℝ) : HasDerivAt (fun y => (R-y)^2) (-2*(R-x)) x := by
    refine (((hasDerivAt_id' x).const_sub R).fun_pow 2).congr_deriv ?_
    norm_num
  have h₁ (x : ℝ) (hx : x ≤ R) : cap x = R-x := max_eq_left (sub_nonneg.mpr hx)
  have h₂ (x : ℝ) (hx : R ≤ x) : cap x = 0 := max_eq_right (sub_nonpos.mpr hx)
  rcases lt_trichotomy r R with hr|rfl|hr
  · rw [h₁ _ hr.le]
    refine (hd _).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hr] with x hx using congrArg (·^2) (h₁ x hx.le)
  · rw [h₂ _ le_rfl,mul_zero]
    have hl : HasDerivWithinAt buffer 0 (Iic R) R := by
      have hh := hd R
      rw [sub_self,mul_zero] at hh
      exact hh.hasDerivWithinAt.congr (fun x hx => congrArg (·^2) (h₁ x hx))
        (congrArg (·^2) (h₁ R le_rfl))
    have ht (x : ℝ) (hx : R ≤ x) : buffer x = 0 := by rw [buffer,h₂ x hx]; norm_num
    have hu : HasDerivWithinAt buffer 0 (Ici R) R :=
      (hasDerivAt_const _ (0:ℝ)).hasDerivWithinAt.congr ht (ht _ le_rfl)
    rw [← hasDerivWithinAt_univ,← Iic_union_Ici (a:=R)]
    exact hl.union hu
  · rw [h₂ _ hr.le,mul_zero]
    refine (hasDerivAt_const _ (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hr] with x hx
    rw [buffer,h₂ x hx.le]; norm_num

theorem continuation_bounds {r : ℝ} (hr : 1 ≤ r) :
    continuation r ∈ Icc (1/1000000:ℝ) 1 := by
  have hp := zero_lt_one.trans_le hr
  rw [continuation,mem_Icc,le_div_iff₀ (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp),
    poly,buffer,cap,ν_rational,μ_rational]
  rcases le_total R r with h|h
  · rw [max_eq_right (sub_nonpos.mpr h)]
    unfold R at h
    constructor <;> nlinarith only [h,sq_nonneg (r-10001/10000)]
  rw [max_eq_left (sub_nonneg.mpr h)]
  unfold R at h ⊢
  constructor
  · nlinarith only [h,sq_nonneg (r-1)]
  · nlinarith only [hr,h,mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr h)]

theorem continuation_eq {r : ℝ} (hr : R ≤ r) : continuation r = tailSpeed μ r := by
  have hp := R_pos.trans_le hr
  rw [continuation,poly,buffer,cap,max_eq_right (sub_nonpos.mpr hr),tailSpeed]
  field_simp
  ring

theorem dcontinuation {r : ℝ} (hr : 1 < r) :
    ∃ z, HasDerivAt continuation z r ∧ z ≤ 1/r := by
  have hp := zero_lt_one.trans hr
  have hi := hasDerivAt_id' r
  have hd : HasDerivAt poly (2*r-μ-10000*cap r) r := by
    refine (((((hi.fun_pow 2).fun_sub (hi.const_mul μ)).add_const ν).fun_add
      ((dbuffer r).const_mul 5000))).congr_deriv ?_
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    ring
  refine ⟨_,hd.fun_div (hi.fun_pow 2) (sq_pos_of_pos hp).ne',?_⟩
  simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [poly,buffer]
  have hc : 0 ≤ cap r := le_max_right _ _
  have hh : μ*r-2*ν ≤ r^2 := by
    rw [μ_rational,ν_rational]
    nlinarith only [hr.le,sq_nonneg (r-1)]
  have he : (2*r-μ-10000*cap r)*r-2*(r^2-μ*r+ν+5000*cap r^2) ≤ r^2 := by
    nlinarith only [hh,mul_nonneg hp.le hc,sq_nonneg (cap r)]
  field_simp
  linarith only [he]

def t := τ/(4*π)
def wall := t*R
def outer (x : ℝ) := continuation (x/t)

theorem t_pos : 0 < t := by unfold t τ; positivity
theorem wall_gt : t < wall := lt_mul_of_one_lt_right t_pos R_gt
theorem wall_pos : 0 < wall := t_pos.trans wall_gt

theorem outer_speed : Speed outer t := by
  have hh {x : ℝ} (hx : t < x) :
      ∃ z, HasDerivAt outer z x ∧ z ≤ 1/x := by
    obtain ⟨z,hz,hu⟩ := dcontinuation ((one_lt_div t_pos).mpr hx)
    refine ⟨_,hz.comp x ((hasDerivAt_id' x).div_const t),?_⟩
    rw [mul_one_div]
    exact (div_le_div_of_nonneg_right hu t_pos.le).trans_eq
      (by have := t_pos; have := t_pos.trans hx; field_simp)
  refine ⟨t_pos.le,?_,?_,?_,?_⟩
  · intro x hx
    exact (by norm_num : (0:ℝ) < 1/1000000).trans_le
      (continuation_bounds ((one_lt_div t_pos).mpr hx).le).1
  · intro x hx
    exact (continuation_bounds ((one_lt_div t_pos).mpr hx).le).2
  · intro x hx
    obtain ⟨_,hd,_⟩ := hh hx
    exact hd.differentiableAt
  · intro x hx
    obtain ⟨_,hd,hu⟩ := hh hx
    rwa [hd.deriv]

end HawkingRadiation.NearHorizon
