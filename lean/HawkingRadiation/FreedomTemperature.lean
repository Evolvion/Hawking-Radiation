import HawkingRadiation.FreedomTangent

/-! # Cubic matching errors preserve the first variation -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {e : ℕ → Exterior} {u R b : ℕ → ℝ} {K : ℝ}

structure Family (e : ℕ → Exterior) (u R b : ℕ → ℝ) (K : ℝ) : Prop where
  exterior : ∀ n, Match (e n) (u n) (R n) (b n)
  virtual : Tendsto u atTop (𝓝[>] 0)
  close : ∀ n, |R n-1|+|b n-1|+|(e n).τ-u n| ≤ K*u n^3

namespace Family

open Match
variable (h : Family e u R b K)
include h

theorem positive (n : ℕ) : 0 < u n := (h.exterior n).positive

theorem zero : Tendsto u atTop (𝓝 0) := (tendsto_nhdsWithin_iff.mp h.virtual).1

theorem nonneg : 0 ≤ K :=
  nonneg_of_mul_nonneg_left ((show 0 ≤ |R 0-1|+|b 0-1|+|(e 0).τ-u 0| by positivity).trans
    (h.close 0)) (pow_pos (h.positive 0) 3)

theorem temperature : Tangent u (fun n => (e n).τ/u n) := by
  apply Tangent.square_bound h.zero h.positive (K := K)
  filter_upwards with n
  have hp := h.positive n
  rw [show (e n).τ/u n-1 = ((e n).τ-u n)/u n by field_simp,abs_div,abs_of_pos hp,
    div_le_iff₀ hp]
  linarith only [h.close n,abs_nonneg (R n-1),abs_nonneg (b n-1)]

theorem cold : Cold e := by
  have he := h.temperature.value.mul h.zero
  rw [mul_zero] at he
  exact he.congr' (.of_forall fun n => div_mul_cancel₀ _ (h.positive n).ne')

theorem radius : Tangent u b := by
  apply Tangent.square_bound h.zero h.positive (K := K)
  filter_upwards [h.zero.eventually_lt_const zero_lt_one] with n hn
  have hp := h.positive n
  have hK := h.nonneg
  exact (le_trans (by linarith only [h.close n,abs_nonneg (R n-1),abs_nonneg ((e n).τ-u n)] :
    |b n-1| ≤ K*u n^3) (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hn.le
      (by decide : 2 ≤ 3)) hK))

theorem scale_bound : ∀ᶠ n in atTop, |dilation (e n) (u n) (R n)-1| ≤ 2*K*u n^2 := by
  filter_upwards [h.zero.eventually_lt_const zero_lt_one] with n hn
  have hp := h.positive n
  have hR := (h.exterior n).radius
  have hr : 0 < R n := by linarith [hR.1]
  rw [dilation,show (e n).τ*R n/u n-1 = (((e n).τ-u n)*R n+u n*(R n-1))/u n by
    field_simp; ring,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos hr,abs_of_pos hp]
  linarith only [h.close n,mul_le_mul_of_nonneg_left hR.2 (abs_nonneg ((e n).τ-u n)),
    mul_le_mul_of_nonneg_right hn.le (abs_nonneg (R n-1)),abs_nonneg (R n-1),
    abs_nonneg (b n-1),abs_nonneg ((e n).τ-u n)]

theorem scale : Tangent u (fun n => dilation (e n) (u n) (R n)) :=
  Tangent.square_bound h.zero h.positive h.scale_bound

theorem bonus_limit : Tangent u (fun n => bonus (2*K) (u n)) := by
  apply Tangent.of_error h.zero h.positive
  have he := (h.zero.add h.zero.sqrt).const_mul (2*(2*K))
  rw [sqrt_zero,zero_add,mul_zero] at he
  refine he.congr' ?_
  filter_upwards with n
  have hp := h.positive n
  unfold bonus
  field_simp
  ring

theorem factor : Tangent u (fun n =>
    liftFactor (b n) (dilation (e n) (u n) (R n)) (2*K) (u n)) :=
  (h.radius.fourth.div h.scale.fourth).mul h.bonus_limit

end Family
end HawkingRadiation.Freedom
