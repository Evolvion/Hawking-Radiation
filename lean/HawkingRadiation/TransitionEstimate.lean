import HawkingRadiation.TransitionDerivative
import HawkingRadiation.TransitionRow

/-! # Integrable bounds for the mixed-wave response -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

open Real

theorem reflected (P : Solution g k (Ioi t)) (hk : 0 < k) (hr : 0 < r) :
    2*(k*r)*‖leftWave P r‖ = ‖P.F r+Complex.I*P.B r‖ := by
  have he : P.F r+Complex.I*P.B r =
      Complex.I * ((2*(k*r):ℝ):ℂ) * leftWave P r := by
    unfold Solution.F Solution.B leftWave
    push_cast
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_of_nonneg
    (by positivity : 0 ≤ 2*(k*r))]

theorem reflected_small (hg : Speed g t) (ho : Outgoing P) (hk : 0 < k) (hr : t < r)
    (ha : k*r ≤ 1) : ‖leftWave P r‖*r ≤ 50/k := by
  have hd := norm_add_le (P.F r) (Complex.I*P.B r)
  rw [← reflected P hk (hg.radius_pos hr),norm_mul,Complex.norm_I,one_mul] at hd
  rw [le_div_iff₀ hk]
  linarith only [hd.trans (row_small hg ho hk hr ha)]

theorem reflected_large (hg : Speed g t) (ho : Outgoing P) (hk : 0 < k) (hr : t < r)
    (ha : 1 ≤ k*r) : ‖leftWave P r‖ * √(k*r) ≤ 50 := by
  have hd := (row_large hg ho hk hr ha).2
  rw [← reflected P hk (hg.radius_pos hr)] at hd
  have hp := mul_pos hk (hg.radius_pos hr)
  apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr hp)
  rw [mul_assoc, ← sq,Real.sq_sqrt hp.le]
  linarith

theorem outer_sum (hg : Speed g t) (ho : Outgoing P) (ht : 0 < t)
    (hk : 0 < k) (hr : t < r) (ha : 1 ≤ k*r) :
    ‖rightWave P r‖ + ‖leftWave P r‖ ≤ 101 := by
  have he := reflected_large hg ho hk hr ha
  have hu := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr ha) (norm_nonneg (leftWave P r))
  have hl : ‖leftWave P r‖ ≤ 50 := by linarith
  have hm := outer_flux ho ht hr
  nlinarith [norm_nonneg (leftWave P r)]

theorem correction_large (hg : Speed g t) (ho : Outgoing P) (hi : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) (hr : t < r) (ha : 1 ≤ k*r) :
    ‖correction (outerRatio P r) (innerRatio Y r)‖ * √(k*r) ≤ 5050 := by
  have hp := zero_lt_one.trans_le (outer_size ho ht hr)
  have hn : 1-‖outerRatio P r*innerRatio Y r‖ ≤ ‖1-outerRatio P r*innerRatio Y r‖ := by
    simpa only [norm_one] using norm_sub_norm_le (1:ℂ) (outerRatio P r*innerRatio Y r)
  have hu : ‖outerRatio P r*innerRatio Y r‖ ≤ ‖outerRatio P r‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (inner_lt hi ht hr).le
  have hv : ‖correction (outerRatio P r) (innerRatio Y r)‖ ≤
      ‖outerRatio P r‖ / (1-‖outerRatio P r‖) := by
    rw [correction,norm_div]
    exact div_le_div₀ (norm_nonneg _) hu (sub_pos.mpr (outer_lt ho ht hr))
      ((sub_le_sub_left hu _).trans hn)
  have hf : ‖outerRatio P r‖ / (1-‖outerRatio P r‖) =
      ‖leftWave P r‖ * (‖rightWave P r‖ + ‖leftWave P r‖) := by
    rw [div_eq_iff (sub_pos.mpr (outer_lt ho ht hr)).ne',outerRatio,norm_div]
    field_simp
    linear_combination -‖leftWave P r‖ * outer_flux ho ht hr
  apply (mul_le_mul_of_nonneg_right (hv.trans_eq hf) (Real.sqrt_nonneg (k*r))).trans
  rw [mul_right_comm]
  exact (mul_le_mul (reflected_large hg ho hk hr ha) (outer_sum hg ho ht hk hr ha)
    (by positivity) (by norm_num)).trans (by norm_num)

theorem correction_bound (hg : Speed g t) (ho : Outgoing P) (hi : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) (hr : t < r) :
    ‖correction (outerRatio P r) (innerRatio Y r)‖ * √(k*r) ≤ 5050+50/(k*t) := by
  rcases le_total (k*r) 1 with ha | ha
  · have hh : ‖correction (outerRatio P r) (innerRatio Y r)‖ ≤ (50/k)/t := by
      rw [correction_eq ho hi ht hr,norm_div,norm_mul]
      exact div_le_div₀ (by positivity) ((mul_le_mul_of_nonneg_left (inner_size hi ht hr).2.2
        (norm_nonneg _)).trans (reflected_small hg ho hk hr ha)) ht
        (mixed_lower ho hi ht hr)
    rw [← div_mul_eq_div_div] at hh
    exact (mul_le_of_le_one_right (norm_nonneg _) (Real.sqrt_le_one.mpr ha)).trans
      (hh.trans (by linarith))
  · exact (correction_large hg ho hi ht hk hr ha).trans (by
      have hh : 0 < 50/(k*t) := by positivity
      linarith)

/-- A bound after removing the factor r⁻¹ of an optical perturbation. -/
def budget (t k : ℝ) := (5050+50/(k*t))/(k*t^2*√k)

theorem budget_pos (ht : 0 < t) (hk : 0 < k) : 0 < budget t k := by
  unfold budget
  positivity

theorem response_bound (hg : Speed g t) (ho : Outgoing P) (hi : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) (hr : t < r) :
    |response P Y r| ≤ budget t k / √r := by
  have hc := correction_bound hg ho hi ht hk hr
  have hx := ht.trans hr
  rw [Real.sqrt_mul hk.le] at hc
  obtain ⟨hl,hu⟩ := value_bounds ho hi ht hk hr
  have hd := Complex.abs_re_le_norm (Complex.I*correction (outerRatio P r) (innerRatio Y r))
  rw [norm_mul,Complex.norm_I,one_mul] at hd
  rw [response,kernel,← value_ratio ho hi ht hk hr,abs_mul,abs_of_pos (by positivity :
    0 < 4*k*value P Y r)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*k))
    hd (abs_nonneg _) (by positivity)).trans ?_
  unfold budget
  field_simp at hc ⊢
  linarith

end HawkingRadiation.Response
