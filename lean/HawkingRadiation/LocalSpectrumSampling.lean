import HawkingRadiation.LocalSpectrumTransfer

/-! # Two simultaneous samples of an L¹ limit

Sample a single short interval and its translate by the test frequency.
The cost of both samples is bounded by twice the global absolute error.
A shrinking interval of width slightly larger than the square root of
that error guarantees a good pair, without requiring any modulus of
continuity of the approximating spectra.
-/

open Filter MeasureTheory Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
namespace LocalSpectrum
open Spectrum

private theorem sample {F : ℝ → ℝ} {a r h : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hh : 0 < h) (hf : ∀ x, 0 ≤ F x) (hi : IntegrableOn F (Ioi 0))
    (hcost : ∫ x in Ioi 0, F x < r^2) :
    ∃ x ∈ Icc a (a+r), F x + F (h+x) ≤ 2*r := by
  have int {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) :
      IntervalIntegrable F volume b c ∧ ∫ y in b..c, F y ≤ ∫ y in Ioi 0, F y := by
    have hu : Icc b c ⊆ Ioi (0:ℝ) := fun _ hx => hb.trans_le hx.1
    refine ⟨(intervalIntegrable_iff_integrableOn_Icc_of_le hbc).mpr (hi.mono_set hu),?_⟩
    rw [intervalIntegral.integral_of_le hbc,← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set hi (.of_forall hf) (Eventually.of_forall fun _ hx => hu hx)
  have hc : a ≤ a+r := le_add_of_nonneg_right hr.le
  obtain ⟨h₁,h₂⟩ := int ha hc
  obtain ⟨h₃,h₄⟩ := int (add_pos hh ha) (add_le_add_right hc h)
  have h₅ : IntervalIntegrable (fun x => F (h+x)) volume a (a+r) := by
    simpa only [add_sub_cancel_left] using h₃.comp_add_left h
  by_contra! hbad
  have ht := intervalIntegral.integral_mono_on hc
    (intervalIntegrable_const (c := 2*r)) (h₁.add h₅) (fun x hx => (hbad x hx).le)
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_add h₁ h₅,
    intervalIntegral.integral_comp_add_left] at ht
  linarith only [hcost,ht,h₂,h₄]

variable {τ : ℕ → ℝ} {D : ℕ → ℝ → ℝ} {μ A : ℝ} {u : ℕ → ℝ} {q : ℝ}

def distance (τ : ℝ) (D : ℝ → ℝ) (μ A k : ℝ) :=
  |(D k*p k-p k)/τ-correction μ A k*p k|

theorem accurate {x : ℕ → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : Tendsto x atTop (𝓝 r))
    (hh : Tendsto (fun n => distance (τ n) (D n) μ A (x n)) atTop (𝓝 0)) :
    Tendsto (fun n => (D n (x n)-1)/τ n) atTop (𝓝 (correction μ A r)) := by
  have hc := (correction_continuousOn μ A).continuousAt (Ioi_mem_nhds hr)
  have hp := (p_continuousAt hr).tendsto.comp hx
  have hu : Tendsto (fun n => (D n (x n)*p (x n)-p (x n))/τ n
      - correction μ A (x n)*p (x n)) atTop (𝓝 0) :=
    (tendsto_zero_iff_abs_tendsto_zero _).mpr hh
  have he := (hu.div hp (p_pos hr).ne').add (hc.tendsto.comp hx)
  rw [zero_div,zero_add] at he
  apply he.congr'
  filter_upwards [hx.eventually_const_lt hr] with n hn
  simp only [Function.comp_apply,Pi.div_apply]
  have hi := p_pos hn
  rw [sub_div, mul_div_cancel_right₀ _ hi.ne',sub_add_cancel,div_right_comm,
    ← sub_one_mul (D n (x n)),mul_div_cancel_right₀ _ hi.ne']

theorem simultaneous (h : SpectralLimit τ D μ A) (hu : ∀ n, 0 < u n) (hq : 0 < q)
    {k : ℝ} (hk : 0 < k) (hl : Tendsto u atTop (𝓝 k)) :
    ∃ x : ℕ → ℝ, (∀ n, 0 < x n) ∧ Tendsto x atTop (𝓝 q) ∧
      Tendsto (fun n => (D n (x n)-1)/τ n) atTop (𝓝 (correction μ A q)) ∧
      Tendsto (fun n => (D n (u n+x n)-1)/τ n) atTop (𝓝 (correction μ A (k+q))) := by
  let F n := distance (τ n) (D n) μ A
  let J n := ∫ x in Ioi 0, F n x
  let r (n : ℕ) := √(J n + 1/((n:ℝ)+1))
  have hi (n) : IntegrableOn (F n) (Ioi 0) :=
    ((((h.integrable n).sub integrable_p).div_const (τ n)).sub (integrable_correction μ A)).abs
  have hp (n) : 0 ≤ J n := integral_nonneg fun _ => abs_nonneg _
  have hr (n) : 0 < r n := sqrt_pos.mpr (add_pos_of_nonneg_of_pos (hp n) (by positivity))
  have hs (n) : J n < r n^2 := by
    rw [show r n^2 = J n+1/((n:ℝ)+1) from Real.sq_sqrt (Real.sqrt_pos.mp (hr n)).le]
    exact lt_add_of_pos_right _ (by positivity)
  have hn : Tendsto r atTop (𝓝 0) := by
    have hh := (h.l1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))).sqrt
    rw [add_zero,sqrt_zero] at hh
    exact hh
  choose x hx hv using fun n => sample hq (hr n) (hu n) (F := F n)
    (fun _ => abs_nonneg _) (hi n) (hs n)
  have ht : Tendsto x atTop (𝓝 q) := by
    have hh := hn.const_add q
    rw [add_zero] at hh
    exact tendsto_const_nhds.squeeze hh (fun n => (hx n).1) (fun n => (hx n).2)
  have hz := hn.const_mul 2
  rw [mul_zero] at hz
  refine ⟨x,fun n => hq.trans_le (hx n).1,ht,accurate hq ht ?_,
    accurate (add_pos hk hq) (hl.add ht) ?_⟩
  · exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
      (.of_forall fun n => (le_add_of_nonneg_right (show 0 ≤ F n (u n+x n) from abs_nonneg _)).trans
        (hv n)) hz
  exact squeeze_zero' (.of_forall fun _ => abs_nonneg _)
    (.of_forall fun n => (le_add_of_nonneg_left (show 0 ≤ F n (x n) from abs_nonneg _)).trans
      (hv n)) hz

end LocalSpectrum

end HawkingRadiation
