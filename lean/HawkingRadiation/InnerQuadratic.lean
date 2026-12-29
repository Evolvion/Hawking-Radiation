import HawkingRadiation.InnerPrimitive
import HawkingRadiation.InnerDenominator

/-! # The common coefficients of the denominator

The shift in the harmonic coordinate is isolated before testing the
square of the projected wave. After this subtraction the varying integrand
obeys the quadratic weight uniformly down to the moving starting point.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density Throat

def phaseCoeff (k : ℝ) :=
  ∫ s in Ioi 0, (W s / AStar) * phase k 1 s

def fieldCoeff (k : ℝ) :=
  ∫ s in Ioi 0, (W s / AStar) * (8*sin (k*s)*variation k s)

namespace RowLimit

variable {e : ℕ → Exterior} {t u m δ : ℕ → ℝ} {r : ℕ → ℝ → ℝ} {k ρ π₀ q : ℝ}
    (h : RowLimit e t u r k ρ π₀ m q δ)
    (w : ∀ n, Row (e n) (t n) k ρ (m n))

include h

theorem phase_limit :
    Tendsto (fun n => K (u n) k (r n) (speed (e n) (t n) (r n)) / t n)
      atTop (𝓝 (phaseCoeff k)) := by
  have hh := h.sharp.test (by positivity : 0 ≤ 5*q^2)
    (f := fun n s => phase k (r n s) s) (g := fun s => phase k 1 s) (by
      filter_upwards with n
      have hr := (h.data n).core.cont
      have hc : ContinuousOn (fun s => phase k (r n s) s) (Ici (u n)) := by
        unfold phase; fun_prop
      exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards with n
      intro s hs
      have hd := h.data n
      have hb := phase_bound hd.core hd.freq hd.one hs.le
      rw [Real.norm_eq_abs,abs_of_nonneg hb.1]
      exact hb.2) (fun s hs =>
        (((h.sharp.collapse hs).pow 3).const_mul 4).mul_const (sin (k*s)^2))
  apply hh.congr'
  filter_upwards with n
  rw [K,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [smul_eq_mul]
  ring

theorem cost_limit :
    Tendsto (fun n => cost (e n) (t n) (u n) ρ π₀ k (r n) / t n)
      atTop (𝓝 (phaseCoeff k)) := by
  have hb : Tendsto (fun n => edge ρ (t n) k (harmonic ρ π₀ (e n))/t n)
      atTop (𝓝 0) := by
    have hh := h.sharp.limit.cold.const_mul (16*q^10)
    rw [mul_zero] at hh
    apply tendsto_const_nhds.squeeze' hh
      (Eventually.of_forall fun n => div_nonneg (h.data n).edge_bound.1 (h.data n).core.pos.le)
    filter_upwards with n
    rw [div_le_iff₀ (h.data n).core.pos]
    exact (h.data n).edge_bound.2.trans_eq (by ring)
  have he := h.phase_limit.add hb
  rw [add_zero] at he
  exact he.congr' (Eventually.of_forall fun n => (add_div ..).symm)

theorem reg_limit {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n => (w n).reg (r n) (m n-k*t n*π₀) s/t n)
      atTop (𝓝 (8*sin (k*s)*variation k s)) := by
  have hh := ((((h.sharp.collapse hs).pow 3).const_mul 4).mul
    ((h.V_limit w hs).sub (h.shift.mul_const (cos (k*s))))).mul
      ((h.free w hs).add_const (sin (k*s)))
  convert hh using 1
  · funext n
    unfold Row.reg regular
    ring
  · congr 1
    ring

theorem main_limit :
    Tendsto (fun n => (w n).mainError (u n) (r n) (speed (e n) (t n) (r n))
      (m n-k*t n*π₀)/(t n)^2) atTop (𝓝 (fieldCoeff k)) := by
  have hh := h.sharp.test (by positivity : 0 ≤ 12080*q^14)
    (f := fun n s => (w n).reg (r n) (m n-k*t n*π₀) s/t n) (by
      filter_upwards with n
      have hr := (h.data n).core.cont
      have hv := (h.data n).cv (w n)
      have hc : ContinuousOn (fun s => (w n).reg (r n) (m n-k*t n*π₀) s/t n)
          (Ici (u n)) := by
        unfold Row.reg regular
        fun_prop
      exact (hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (by
      filter_upwards with n
      intro s hs
      have hd := h.data n
      rw [Real.norm_eq_abs,abs_div,abs_of_pos hd.core.pos,div_le_iff₀ hd.core.pos]
      exact (hd.regular_bound (w n) hs.le).trans_eq (by ring))
    (fun s hs => h.reg_limit w hs)
  apply hh.congr'
  filter_upwards with n
  rw [Row.mainError,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s _
  simp only [smul_eq_mul]
  ring

theorem edge_limit :
    Tendsto (fun n => ((w n).edgeCost - edge ρ (t n) k (harmonic ρ π₀ (e n)))/(t n)^2)
      atTop (𝓝 0) := by
  have hh := (h.sharp.limit.cold.add h.drift).const_mul (308*q^18)
  rw [add_zero,mul_zero] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards with n
  have ht := (h.data n).core.pos
  rw [abs_div,abs_of_nonneg (sq_nonneg (t n)),div_le_iff₀ (by positivity)]
  exact ((h.data n).edge_error (w n)).trans_eq (by ring)

end RowLimit

def correctionCoeff (ρ π₀ k : ℝ) :=
  fieldCoeff k - (ρ^2*k*π₀)^2 - 2*k^2

def waveCoeff (ρ π₀ k : ℝ) :=
  correctionCoeff ρ π₀ k + (π*muStar*k + phaseCoeff k)*phaseCoeff k

structure AtFrequency {e : ℕ → Exterior} {t D N : ℕ → ℝ} {M : ℕ → ℂ}
    {k ρ : ℝ} (p : ∀ n, Projected (e n) (t n) k ρ (D n) (N n) (M n))
    (u : ℕ → ℝ) (r : ℕ → ℝ → ℝ) (π₀ q : ℝ) (δ : ℕ → ℝ) : Prop where
  sharp : Sharp e t u r
  ready : ∀ n, Ready (p n) (u n) π₀ q (δ n) (r n)
  drift : Tendsto δ atTop (𝓝 0)
  price : Tendsto (fun n => (t n+δ n)*first (u n) (speed (e n) (t n) (r n))/t n)
    atTop (𝓝 0)
  wall : Tendsto (fun n => (N n-1)/t n) atTop (𝓝 (π*muStar*k))

namespace AtFrequency

variable {e : ℕ → Exterior} {t D N u δ : ℕ → ℝ} {M : ℕ → ℂ} {r : ℕ → ℝ → ℝ}
    {k ρ π₀ q : ℝ} {p : ∀ n, Projected (e n) (t n) k ρ (D n) (N n) (M n)}
    (h : AtFrequency p u r π₀ q δ)

include h

theorem rows : RowLimit e t u r k ρ π₀ (fun n => (M n).re/ρ^2) q δ :=
  ⟨h.sharp,fun n => (h.ready n).toSetup,h.drift⟩

theorem real_limit :
    Tendsto (fun n => (M n).re/t n) atTop (𝓝 (ρ^2*k*π₀)) := by
  have hh := (h.rows.shift.add_const (k*π₀)).const_mul (ρ^2)
  rw [zero_add,← mul_assoc] at hh
  apply hh.congr'
  filter_upwards with n
  have hr : 0 < ρ := by linarith only [(h.ready n).wall]
  have ht := (h.ready n).core.pos
  field_simp
  ring

theorem imag_limit :
    Tendsto (fun n => (p n).J/(t n)^2) atTop (𝓝 0) := by
  have hh := (h.sharp.limit.cold.pow 2).const_mul (q^10)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hh
  apply tendsto_const_nhds.squeeze' hh
    (Eventually.of_forall fun n => div_nonneg (p n).tail.1 (sq_nonneg _))
  filter_upwards with n
  have ht := (h.ready n).core.pos
  rw [div_le_iff₀ (by positivity)]
  exact (h.ready n).imag.trans_eq (by ring)

theorem wall_limit : Tendsto N atTop (𝓝 1) := by
  have hh := (h.wall.mul h.sharp.limit.cold).add_const 1
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (h.ready n).core.pos.ne',sub_add_cancel]

theorem shift_limit :
    Tendsto (fun n => (p n).row.shiftError (u n) (r n) (speed (e n) (t n) (r n))
      ((M n).re/ρ^2-k*t n*π₀)/(t n)^2) atTop (𝓝 0) := by
  have hh := h.price.const_mul (40*q^6)
  rw [mul_zero] at hh
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards with n
  have ht := (h.ready n).core.pos
  rw [abs_div,abs_of_nonneg (sq_nonneg (t n)),div_le_iff₀ (by positivity)]
  exact (h.ready n).shift_bound.trans_eq (by field_simp)

theorem correction_limit :
    Tendsto (fun n => (p n).correction (u n) π₀ (r n)/(t n)^2)
      atTop (𝓝 (correctionCoeff ρ π₀ k)) := by
  let w := fun n => (p n).row
  have hh := ((((h.rows.main_limit w).add (h.rows.edge_limit w)).sub
    (h.real_limit.pow 2)).sub (h.wall_limit.const_mul (2*k^2))).sub h.imag_limit
  have hl := hh.add h.shift_limit
  rw [add_zero,mul_one,sub_zero,add_zero] at hl
  apply hl.congr'
  filter_upwards with n
  have ht := (h.ready n).core.pos
  rw [(h.ready n).split,Projected.rem]
  unfold w
  field_simp

theorem denom_limit :
    Tendsto (fun n => (1-(p n).d)/t n) atTop (𝓝 (phaseCoeff k)) := by
  have hh := (h.correction_limit.mul h.sharp.limit.cold).add h.rows.cost_limit
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  have ht := (h.ready n).core.pos
  unfold Projected.correction
  field_simp
  ring

theorem wave_limit : Tendsto D atTop (𝓝 1) := by
  have hh := (h.sharp.limit.cold.const_mul (15000*q^23)).mul_const (1+1/k^2)
  rw [mul_zero,zero_mul] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_const_nhds.squeeze' hh (Eventually.of_forall fun _ => norm_nonneg _)
  filter_upwards with n
  rw [Real.norm_eq_abs]
  exact (h.ready n).wave_bound

theorem power_limit :
    Tendsto (fun n => powerError (e n) (t n) (u n) ρ π₀ k (D n) (N n) (r n)/(t n)^2)
      atTop (𝓝 (waveCoeff ρ π₀ k)) := by
  have hh := (h.wave_limit.mul h.correction_limit).add
    ((h.wall.add (h.wave_limit.mul h.denom_limit)).mul h.rows.cost_limit)
  rw [one_mul,one_mul] at hh
  apply hh.congr'
  filter_upwards with n
  rw [(p n).error_eq (by linarith only [(h.ready n).wall])]
  ring

end AtFrequency

end HawkingRadiation.Inner
