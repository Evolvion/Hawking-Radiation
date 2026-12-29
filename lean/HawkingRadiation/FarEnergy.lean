import HawkingRadiation.FarGeometry

/-!
# Logarithmic energy estimate for distant matter

The modified energy removes the regular part V of the physical potential.
The monotone majorants from the field equations then give a bound depending
only on the local metric at the initial radius, even with no ADM bound.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer.Far

variable {e : Exterior} {k t B r L : ℝ} {w : Wave (thermal e t) k (Ioi t)}

def modified (w : Wave (thermal e t) k (Ioi t)) (r : ℝ) :=
  w.freeEnergy r - V e t r * w.Y r ^ 2 / k ^ 2

def control (e : Exterior) (t k B r : ℝ) :=
  2 * ((1 - A e t r) / (k * B) + J e t r / k ^ 2)

theorem dmodified (w : Wave (thermal e t) k (Ioi t)) (ht : 0 < t) (hk : 0 < k)
    (hr : t < r) : HasDerivAt (modified w)
      (-(2 * w.Y r * w.Z r) * (f e t r * deriv (A e t) r / (k * r)) -
        deriv (V e t) r * (w.Y r ^ 2 / k ^ 2)) r := by
  have hg := thermal_speed e ht
  have hr₀ := ht.trans hr
  have h₀ := hg.pos hr
  have hv := (variation e ht hr).1.hasDerivAt
  refine ((w.dfreeEnergy hg hk hr).fun_sub ((hv.fun_mul
    ((w.dY hg hk hr).fun_pow 2)).div_const (k ^ 2))).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have he := potential e ht hr
  field_simp at he ⊢
  linear_combination 2 * k * w.Y r * w.Z r * he

theorem modified_gap (w : Wave (thermal e t) k (Ioi t)) (ht : 0 < t)
    (hr : t < r) :
    |modified w r - w.freeEnergy r| ≤ 3 * q e t r / k ^ 2 * w.freeEnergy r := by
  rw [modified, sub_right_comm, sub_self, zero_sub, abs_neg, abs_div, abs_mul,
    abs_of_nonneg (sq_nonneg (w.Y r)), abs_of_nonneg (sq_nonneg k), div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul (V_bound e ht hr)
    (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _) (by have := q_pos e ht hr; positivity))
    (sq_nonneg _)

theorem modified_lower (w : Wave (thermal e t) k (Ioi t)) (ht : 0 < t) (hk : 0 < k)
    (hB : t < B) (hr : B ≤ r) (hs : 6 * q e t B ≤ k ^ 2) :
    w.freeEnergy r ≤ 2 * modified w r := by
  have hr' := hB.trans_le hr
  have hm := q_anti e ht hB hr' hr
  have hc : 3 * q e t r / k ^ 2 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hf : 0 ≤ w.freeEnergy r := add_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith [(abs_le.mp (modified_gap w ht hr')).1, mul_le_mul_of_nonneg_right hc hf]

private theorem log_error {x y d : ℝ} (hx : 0 < x) (hxy : x ≤ 2 * y)
    (hd : 0 ≤ d) (he : |y - x| ≤ d * x) : |log y - log x| ≤ 2 * d := by
  have hy : 0 < y := by linarith
  obtain ⟨hl, hu⟩ := abs_le.mp he
  rw [abs_le]
  constructor
  · have h₀ := log_le_sub_one_of_pos (div_pos hx hy)
    rw [log_div hx.ne' hy.ne'] at h₀
    have h₁ : x / y ≤ 2 * d + 1 := by
      rw [div_le_iff₀ hy]
      linarith [mul_le_mul_of_nonneg_left hxy hd]
    linarith
  · have h₀ := log_le_sub_one_of_pos (div_pos hy hx)
    rw [log_div hy.ne' hx.ne'] at h₀
    have h₁ : y / x ≤ d + 1 := by rw [div_le_iff₀ hx]; linarith
    linarith

theorem log_gap (ht : 0 < t) (hk : 0 < k) (hB : t < B) (hr : B ≤ r)
    (hs : 6 * q e t B ≤ k ^ 2) (hp : 0 < w.freeEnergy r) :
    |log (modified w r) - log (w.freeEnergy r)| ≤ 6 * q e t B / k ^ 2 := by
  have hr' := hB.trans_le hr
  have hq := q_pos e ht hr'
  refine (log_error hp (modified_lower w ht hk hB hr hs) (by positivity)
    (modified_gap w ht hr')).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by linarith [q_anti e ht hB hr' hr]) (sq_nonneg _)

theorem control_bounds (e : Exterior) (ht : 0 < t) (hk : 0 < k) (hB : t < B)
    (hr : B ≤ r) :
    0 ≤ control e t k B r ∧ control e t k B r ≤
      2 * δ e t B / (k * B) + 38 * q e t B / k ^ 2 := by
  have hB₀ := ht.trans hB
  have hr' := hB.trans_le hr
  have ha := (A_bounds e ht hr').2
  obtain ⟨hj, hj'⟩ := J_bounds e ht hr'
  have ha' : A e t B ≤ A e t r :=
    e.lapse_mono ((one_lt_div ht).mpr hB).le ((one_lt_div ht).mpr hr').le
      (div_le_div_of_nonneg_right hr ht.le)
  unfold control
  constructor
  · have := sub_nonneg.mpr ha
    positivity
  have h₁ := div_le_div_of_nonneg_right (show 1 - A e t r ≤ δ e t B by
    linarith [(δ_bounds e ht hB).2.2.2.1]) (mul_pos hk hB₀).le
  have h₂ := div_le_div_of_nonneg_right (show J e t r ≤ 19 * q e t B by
    linarith [q_anti e ht hB hr' hr]) (sq_nonneg k)
  simp only [div_eq_mul_inv] at h₁ h₂ ⊢
  linarith

theorem dcontrol (e : Exterior) (ht : 0 < t) (hr : t < r) (B k : ℝ) :
    HasDerivAt (control e t k B)
      (-2 * (deriv (A e t) r / (k * B) + -deriv (J e t) r / k ^ 2)) r := by
  refine (((((dA e ht hr).differentiableAt.hasDerivAt.const_sub 1).div_const
    (k * B)).fun_add ((variation e ht hr).2.1.hasDerivAt.div_const (k ^ 2))).const_mul
      2).congr_deriv ?_
  ring

theorem modified_rate (w : Wave (thermal e t) k (Ioi t)) (ht : 0 < t) (hk : 0 < k)
    (hB : t < B) (hr : B ≤ r) (hs : 6 * q e t B ≤ k ^ 2)
    (hp : 0 < w.freeEnergy r) :
    DifferentiableAt ℝ (fun x => log (modified w x)) r ∧
    |deriv (fun x => log (modified w x)) r| ≤ -deriv (control e t k B) r := by
  have hr' := hB.trans_le hr
  have hB₀ := ht.trans hB
  have hr₀ := ht.trans hr'
  have hl := modified_lower w ht hk hB hr hs
  have hm : 0 < modified w r := by linarith
  have he := (dmodified w ht hk hr').log hm.ne'
  refine ⟨he.differentiableAt, ?_⟩
  rw [he.deriv, (dcontrol e ht hr' B k).deriv, abs_div, abs_of_pos hm, div_le_iff₀ hm]
  have hv := (variation e ht hr').2.2
  have hj : 0 ≤ -deriv (J e t) r := (abs_nonneg _).trans hv
  have ha := A_slope e ht hr'
  have hf := f_bounds e ht hr'
  have h₁ : |-(2 * w.Y r * w.Z r)| ≤ w.freeEnergy r := by
    rw [abs_neg, abs_le, Wave.freeEnergy]
    constructor <;> nlinarith [sq_nonneg (w.Y r + w.Z r), sq_nonneg (w.Y r - w.Z r)]
  have h₂ : |f e t r * deriv (A e t) r / (k * r)| ≤ deriv (A e t) r / (k * B) := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hf.1.le ha) (by positivity))]
    exact div_le_div₀ ha (mul_le_of_le_one_left ha hf.2.le) (by positivity)
      (mul_le_mul_of_nonneg_left hr hk.le)
  have h₃ : |w.Y r ^ 2 / k ^ 2| ≤ w.freeEnergy r / k ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul]
  have hx := mul_le_mul h₁ h₂ (abs_nonneg _) hp.le
  have hy := mul_le_mul hv h₃ (abs_nonneg _) hj
  have hd := mul_le_mul_of_nonneg_right hl (show 0 ≤ deriv (A e t) r / (k * B) +
    -deriv (J e t) r / k ^ 2 by positivity)
  simp only [div_eq_mul_inv] at hx hy hd ⊢
  linarith only [hx, hy, hd]

private theorem primitive_bound {F G : ℝ → ℝ} (h : ∀ x, B ≤ x →
    DifferentiableAt ℝ F x ∧ DifferentiableAt ℝ G x ∧ |deriv F x| ≤ -deriv G x)
    (hr : B ≤ r) : |F r - F B| ≤ G B - G r := by
  have hm : MonotoneOn (fun x => F x - G x) (Ici B) := by
    apply mono_of_deriv (convex_Ici B)
    intro x hx
    obtain ⟨hf, hg, he⟩ := h x hx
    refine ⟨_, hf.hasDerivAt.fun_sub hg.hasDerivAt, ?_⟩
    linarith [(abs_le.mp he).1]
  have ha : AntitoneOn (fun x => F x + G x) (Ici B) := by
    apply anti_of_deriv (convex_Ici B)
    intro x hx
    obtain ⟨hf, hg, he⟩ := h x hx
    refine ⟨_, hf.hasDerivAt.fun_add hg.hasDerivAt, ?_⟩
    linarith [(abs_le.mp he).2]
  rw [abs_le]
  have h₁ := hm (mem_Ici.mpr le_rfl) hr hr
  have h₂ := ha (mem_Ici.mpr le_rfl) hr hr
  dsimp only at h₁ h₂
  constructor <;> linarith

theorem finite_log_bound (w : Wave (thermal e t) k (Ioi t)) (ht : 0 < t) (hk : 0 < k)
    (hB : t < B) (hr : B ≤ r) (hs : 6 * q e t B ≤ k ^ 2)
    (hp : ∀ x, B ≤ x → 0 < w.freeEnergy x) :
    |log (w.freeEnergy r) - log (w.freeEnergy B)| ≤
      2 * δ e t B / (k * B) + 50 * q e t B / k ^ 2 := by
  have he := primitive_bound (F := fun x => log (modified w x)) (G := control e t k B)
    (fun x hx => by
      obtain ⟨hf, hf'⟩ := modified_rate w ht hk hB hx hs (hp x hx)
      exact ⟨hf, (dcontrol e ht (hB.trans_le hx) B k).differentiableAt, hf'⟩) hr
  have h₁ := log_gap ht hk hB hr hs (hp _ hr)
  have h₂ := log_gap ht hk hB le_rfl hs (hp _ le_rfl)
  have h₃ := (control_bounds e ht hk hB hr).1
  have h₄ := (control_bounds e ht hk hB le_rfl).2
  rw [abs_le] at he h₁ h₂ ⊢
  simp only [div_eq_mul_inv] at he h₁ h₂ h₄ ⊢
  constructor <;> linarith

/-- The true far-tail estimate. It is enough that δ(B)/(kB)² ≤ 1/6.
The normalization of the positive free energy cancels. -/
theorem log_bound (w : Wave (thermal e t) k (Ioi t)) (ht : 0 < t) (hk : 0 < k)
    (hB : t < B) (hs : 6 * δ e t B ≤ (k * B) ^ 2)
    (hL : 0 < L) (hl : Tendsto w.freeEnergy atTop (𝓝 L)) :
    |log L - log (w.freeEnergy B)| ≤
      2 * δ e t B / (k * B) + 50 * δ e t B / (k * B) ^ 2 := by
  have hB₀ := ht.trans hB
  have hs' : 6 * q e t B ≤ k ^ 2 := by
    rw [q, ← mul_div_assoc, div_le_iff₀ (by positivity), ← mul_pow]
    exact hs
  have hp (x : ℝ) (hx : B ≤ x) := w.positive_of_limit (thermal_speed e ht)
    hL hl (hB.trans_le hx)
  apply le_of_tendsto (((hl.log hL.ne').sub_const (log (w.freeEnergy B))).abs)
  filter_upwards [eventually_ge_atTop B] with x hx
  exact (finite_log_bound w ht hk hB hx hs' hp).trans_eq (by
    unfold q; field_simp)

end HawkingRadiation.Transfer.Far
