import HawkingRadiation.ReferenceWaveRow

/-! # Exact first variation of the incoming field

The core energy loss is a positive integral in harmonic time. Its
majorant is integrable independently of the size of the charged
region in that coordinate. The region between the core and the cut
has only quadratic energy loss.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open Transfer Throat

variable {e : Exterior} {t α δ μ k s : ℝ} {Q : Solution (thermal e t) k (Ioi t)}

def decay (s : ℝ) := 1/(1+s)^2

theorem decay_integral :
    IntegrableOn decay (Ioi 0) ∧ (∫ s in Ioi 0, decay s) = 1 := by
  let F (s : ℝ) := -1/(1+s)
  have hc : ContinuousWithinAt F (Ici 0) 0 := by
    unfold F
    fun_prop (disch := norm_num)
  have hd (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : HasDerivAt F (decay s) s := by
    have hp : 0 < s := hs
    refine ((hasDerivAt_const s (-1:ℝ)).fun_div ((hasDerivAt_id' s).const_add 1)
      (by positivity)).congr_deriv ?_
    unfold decay
    ring
  have hp (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) : 0 ≤ decay s := by unfold decay; positivity
  have hh : Tendsto F atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left _ 1 tendsto_id)
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hd hp hh,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hd hp hh]
  norm_num [F]

def rate (Q : Solution (thermal e t) k (Ioi t)) (δ s : ℝ) :=
  4 * (rad δ s)^3 * V Q (rad δ s)^2 * W s / e.A 1

def core (Q : Solution (thermal e t) k (Ioi t)) (δ : ℝ) :=
  (Ioi (start δ)).indicator (rate Q δ)

def majorant (α k : ℝ) := 160*(linear α*k+1)^2/α

def lossBound (α k : ℝ) := 69120*(edge α*k)^2 + majorant α k

section
variable (h : Profile e t α δ μ) (hi : Incoming Q) (hk : 0 < k)
include h

theorem core_identity (hi : Incoming Q) :
    IntegrableOn (core Q δ) (Ioi 0) ∧
    (∫ s in Ioi 0, core Q δ s) = (energy Q 2-Complex.normSq (Q.field (t*12)))/t := by
  let F (s : ℝ) := -(energy Q (rad δ s))/t
  have hd (s : ℝ) (hs : start δ ≤ s) : HasDerivAt F (rate Q δ s) s := by
    apply (((denergy Q h.time (h.region hs).1).comp s (h.drad hs)).neg.div_const t).congr_deriv
    have ht := h.time
    unfold rate
    field_simp
  have hc := (hd _ le_rfl).continuousAt.continuousWithinAt (s := Ici (start δ))
  have hd' (s : ℝ) (hs : s ∈ Ioi (start δ)) := hd s (le_of_lt hs)
  have hp (s : ℝ) (hs : s ∈ Ioi (start δ)) : 0 ≤ rate Q δ s := by
    have hx := Density.W_pos (h.start_pos.trans hs)
    have hr := zero_lt_one.trans (h.region (le_of_lt hs)).1
    have ha := e.A_pos (r := 1) le_rfl
    unfold rate
    positivity
  have hh : Tendsto F atTop (𝓝 (-Complex.normSq (Q.field (t*12))/t)) :=
    (((energy_limit Q hi h.time).comp (rad_tendsto h.charge.1)).neg.div_const _)
  have he := integral_Ioi_of_hasDerivAt_of_nonneg hc hd' hp hh
  have ht := integrableOn_Ioi_deriv_of_nonneg hc hd' hp hh
  constructor
  · rw [core,integrableOn_indicator_iff measurableSet_Ioi,Ioi_inter_Ioi,max_eq_left h.start_pos.le]
    exact ht
  · rw [core,setIntegral_indicator measurableSet_Ioi,Ioi_inter_Ioi,max_eq_right h.start_pos.le,he]
    unfold F
    rw [at_start h.charge.1]
    ring

include hi hk

theorem domination (hs : 0 < s) : ‖core Q δ s‖ ≤ majorant α k * decay s := by
  have ha := h.positive
  by_cases hu : s ∈ Ioi (start δ)
  · rw [core,indicator_of_mem hu]
    have hl := (mem_Ioi.mp hu).le
    have hb := (core_bounds h hi hl).2
    have hc := linear_bound h hi hk hl
    have hh : |V Q (rad δ s)| * (1+s) ≤ (linear α*k+1)*s := by
      linarith only [hc,mul_le_mul_of_nonneg_right hb hs.le]
    have he := pow_le_pow_left₀ (by positivity) hh 2
    rw [mul_pow,sq_abs,mul_pow (linear α*k+1)] at he
    have hr := h.region hl
    have hr' := zero_lt_one.trans hr.1
    have hx := Density.W_pos hs
    have hp := e.A_pos (r := 1) le_rfl
    rw [rate,Real.norm_of_nonneg (by positivity)]
    calc
      _ ≤ 4 * 2^3 * V Q (rad δ s)^2 * (5/s^2)/α := by
        apply div_le_div₀ (by positivity) _ ha h.floor
        exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hr'.le hr.2 3) (by norm_num)) (sq_nonneg _))
          (Density.W_upper hs) hx.le (by positivity)
      _ ≤ _ := by
        unfold majorant decay
        field_simp
        linarith only [he]
  · rw [core,indicator_of_notMem hu,norm_zero]
    unfold majorant decay
    positivity

theorem loss_bound (ht : t ≤ 1) :
    |(1-Complex.normSq (Q.field (t*12)))/t| ≤ lossBound α k := by
  have hu := norm_integral_le_of_norm_le
    (decay_integral.1.const_mul (majorant α k))
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ hs => domination h hi hk hs)
  rw [Real.norm_eq_abs,(core_identity h hi).2,integral_const_mul,decay_integral.2,mul_one] at hu
  have hv := (middle_loss h hi hk).trans (mul_le_of_le_one_right (by positivity) ht)
  rw [show (1-Complex.normSq (Q.field (t*12)))/t =
    (1-energy Q 2)/t + (energy Q 2-Complex.normSq (Q.field (t*12)))/t by ring]
  exact (abs_add_le _ _).trans (add_le_add hv hu)

end

section Limits
variable {e : ℕ → Exterior} {t δ μ : ℕ → ℝ} {A : ℝ}
  {Q : ∀ n, Solution (thermal (e n) (t n)) k (Ioi (t n))}
  (h : ∀ n, Profile (e n) (t n) α (δ n) (μ n)) (hi : ∀ n, Incoming (Q n))
  (hk : 0 < k) (ht : Tendsto t atTop (𝓝 0))

include h hi hk ht

theorem rate_limit (ha : Tendsto (fun n => (e n).A 1) atTop (𝓝 A))
    (hA : 0 < A) (hs : 0 < s) :
    Tendsto (fun n => core (Q n) (δ n) s) atTop
      (𝓝 (2*((1-cos (2*k*s))*W s)/A)) := by
  have hv : ∀ᶠ n in atTop, start (δ n) < s := by
    have hx := ht.div_const α
    rw [zero_div] at hx
    exact (hx.eventually_lt_const hs).mono fun n hn => (h n).start_mem.2.trans_lt hn
  have hu : Tendsto (fun n => V (Q n) (rad (δ n) s)) atTop (𝓝 (sin (k*s))) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hh := ht.const_mul (15*linear α*k^2*s/α + 2*edge α*k + k/α)
    rw [mul_zero] at hh
    refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
    filter_upwards [hv] with n hn
    rw [Real.dist_eq]
    exact phase (h n) (hi n) hk hn.le
  have hr : Tendsto (fun n => rad (δ n) s) atTop (𝓝 1) := by
    have hx := ((ht.div_const α).div_const s).add_const 1
    rw [zero_div,zero_div,zero_add] at hx
    refine tendsto_const_nhds.squeeze' hx
      (.of_forall fun n => (rad_gt (h n).charge.1 hs).le) ?_
    filter_upwards [hv] with n hn
    exact sub_le_iff_le_add.mp ((le_div_iff₀ hs).mpr ((h n).rad_bound hn.le))
  have hh := ((((hr.pow 3).const_mul 4).mul (hu.pow 2)).mul_const (W s)).div ha hA.ne'
  rw [show 4*(1:ℝ)^3*sin (k*s)^2*W s/A = 2*((1-cos (2*k*s))*W s)/A by
    rw [mul_assoc (2:ℝ) k,cos_two_mul']
    have he := sin_sq_add_cos_sq (k*s)
    rw [show cos (k*s)^2 = 1-sin (k*s)^2 by linarith only [he]]
    ring] at hh
  apply hh.congr'
  filter_upwards [hv] with n hn
  rw [core,indicator_of_mem (mem_Ioi.mpr hn)]
  rfl

theorem incoming_limit (ha : Tendsto (fun n => (e n).A 1) atTop (𝓝 A)) (hA : 0 < A) :
    Tendsto (fun n => (1-Complex.normSq ((Q n).field (t n*12)))/t n)
      atTop (𝓝 (loss k/A)) := by
  have hm : Tendsto (fun n => (1-energy (Q n) 2)/t n) atTop (𝓝 0) := by
    have hh := ht.const_mul (69120*(edge α*k)^2)
    rw [mul_zero] at hh
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr (tendsto_const_nhds.squeeze hh
      (fun _ => abs_nonneg _) (fun n => middle_loss (h n) (hi n) hk))
  have hl : Tendsto (fun n => ∫ s in Ioi 0, core (Q n) (δ n) s) atTop
      (𝓝 (∫ s in Ioi 0, 2*((1-cos (2*k*s))*W s)/A)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun s => majorant α k * decay s)
      (.of_forall fun n => (core_identity (h n) (hi n)).1.aestronglyMeasurable)
      (.of_forall fun n => (ae_restrict_mem measurableSet_Ioi).mono fun _ hs =>
        domination (h n) (hi n) hk hs) (decay_integral.1.const_mul _) ?_
    exact (ae_restrict_mem measurableSet_Ioi).mono fun _ hs => rate_limit h hi hk ht ha hA hs
  rw [integral_div,integral_const_mul,← loss] at hl
  have hh := hm.add hl
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [(core_identity (h n) (hi n)).2]
  ring

end Limits

end HawkingRadiation.ReferenceWave
