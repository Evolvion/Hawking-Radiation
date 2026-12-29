import HawkingRadiation.FarCompare
import HawkingRadiation.FarEnergy
import HawkingRadiation.WallCost

/-!
# Comparing the true and Schwarzschild wall densities

The same finite inequality applies to every frequency. Its first term
is proportional to the excess mass visible within a finite radius. The
second term, from matter beyond the cut, decays as the cut goes out.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Transfer.Far

variable {e : Exterior} {k a t m B h : ℝ} {w : Wave (thermal e t) k (Ioi t)}
  {P : Solution (thermal e t) k (Ioi t)}
  {v : Wave (schwarzschild m) k (Ioi m)}
  {Q : Solution (schwarzschild m) k (Ioi m)}

def mass (e : Exterior) (t r : ℝ) := r * (1 - thermal e t r)

theorem mass_eq (e : Exterior) (ht : 0 < t) (r : ℝ) :
    mass e t r = t * e.Mg (r / t) := by
  rw [mass, thermal, Exterior.Mg, ← mul_assoc, mul_div_cancel₀ _ ht.ne']

theorem mass_mono (e : Exterior) (ht : 0 < t) : MonotoneOn (mass e t) (Ioi t) := by
  intro x hx y hy hxy
  rw [mass_eq e ht, mass_eq e ht]
  exact mul_le_mul_of_nonneg_left (e.optical_mass_mono
    ((one_lt_div ht).mpr hx).le ((one_lt_div ht).mpr hy).le
    (div_le_div_of_nonneg_right hxy ht.le)) ht.le

theorem mass_pos (e : Exterior) (ht : 0 < t) (ha : t < a) : 0 < mass e t a := by
  rw [mass_eq e ht]
  have hr := ((one_lt_div ht).mpr ha).le
  exact mul_pos ht (zero_lt_one.trans_le ((e.mass_ge_one hr).trans (e.M_le_Mg hr)))

theorem mass_gap (ht : 0 < t) (ha : t < a) (hm : m = mass e t a)
    {r : ℝ} (hr : r ∈ Icc a B) :
    |r * (thermal e t r - schwarzschild m r)| ≤ mass e t B - m := by
  have hr' := ha.trans_le hr.1
  have hr₀ := ht.trans hr'
  have hu := mass_mono e ht ha hr' hr.1
  have hv := mass_mono e ht hr' (hr'.trans_le hr.2) hr.2
  rw [show r * (thermal e t r - schwarzschild m r) = m - mass e t r by
    unfold mass schwarzschild; field_simp; ring, abs_of_nonpos (by linarith)]
  linarith

theorem model_floor (ha : m < a) (hm : 0 ≤ m) (hs : 6 * m ≤ a)
    {r : ℝ} (hr : a ≤ r) : 1 / 2 ≤ schwarzschild m r := by
  have hr₀ := (hm.trans_lt ha).trans_le hr
  rw [schwarzschild, le_sub_comm, div_le_iff₀ hr₀]
  linarith

open Schwarzschild in
theorem model_tail (hv : Reflecting v a) (ho : Outgoing Q) (hm : 0 ≤ m)
    (hk : 0 < k) (ha : m < a) (hab : a ≤ B) :
    k ^ 2 * v.freeEnergy B ≤ (Q.N a)⁻¹ + 3 * m / B := by
  have he : MonotoneOn (fun r => adjusted v r - 3 * m / r) (Ici a) := by
    apply mono_of_deriv (convex_Ici a)
    intro x hx
    have hx₀ := (hm.trans_lt ha).trans_le hx
    refine ⟨_, (dadjusted v hm hk (ha.trans_le hx)).fun_sub
      ((hasDerivAt_const x (3 * m)).fun_div (hasDerivAt_id' x) hx₀.ne'), ?_⟩
    field_simp
    linarith only [mul_le_mul_of_nonneg_left (weight_top hv hm ha hx) hm]
  have hz : Tendsto (fun r : ℝ => 3 * m / r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul
      (3 * m)
  have he' : adjusted v B - 3 * m / B ≤ (Q.N a)⁻¹ - 1 := by
    have ht := (adjusted_tendsto v hv ho hm ha).sub hz
    rw [sub_zero] at ht
    apply ge_of_tendsto ht
    filter_upwards [eventually_ge_atTop B] with x hx using he hab (hab.trans hx) hx
  have hb₀ := (hm.trans_lt ha).trans_le hab
  have hp := (speed hm).pos (ha.trans_le hab)
  have h₁ : 0 ≤ 1 - v.u B ^ 2 := by
    linarith [hv.field_le_one (speed hm) ha hab, sq_nonneg (v.v B)]
  have h₂ : schwarzschild m B ^ 2 ≤ 1 :=
    pow_le_one₀ hp.le ((speed hm).le (ha.trans_le hab))
  unfold adjusted at he'
  linarith [mul_nonneg (show 0 ≤ m * schwarzschild m B / B by positivity) h₁]

theorem wave_tail (hw : Reflecting w a) (ho : Outgoing P) (ht : 0 < t)
    (hk : 0 < k) (ha : t < a) (hab : a ≤ B) (hs : 6 * δ e t B ≤ (k * B) ^ 2) :
    0 < k ^ 2 * w.freeEnergy B ∧
    |log (P.N a) + log (k ^ 2 * w.freeEnergy B)| ≤
      2 * δ e t B / (k * B) + 50 * δ e t B / (k * B) ^ 2 := by
  have hp := ho.N_pos ht.le hk ha
  have hL : 0 < (P.N a)⁻¹ / k ^ 2 := by positivity
  have hl : Tendsto w.freeEnergy atTop (𝓝 ((P.N a)⁻¹ / k ^ 2)) := by
    apply ((ho.reflecting_energy hw ht.le ha).div_const (k ^ 2)).congr'
    filter_upwards with x
    exact mul_div_cancel_left₀ _ (pow_ne_zero 2 hk.ne')
  have he := log_bound w ht hk (ha.trans_le hab) hs hL hl
  have he₀ := w.positive_of_limit (thermal_speed e ht) hL hl (ha.trans_le hab)
  rw [log_div (inv_pos.mpr hp).ne' (pow_ne_zero 2 hk.ne'), log_inv,
    show -log (P.N a) - log (k ^ 2) - log (w.freeEnergy B) =
      -(log (P.N a) + (log (k ^ 2) + log (w.freeEnergy B))) by ring, abs_neg,
    ← log_mul (pow_ne_zero 2 hk.ne') he₀.ne'] at he
  exact ⟨by positivity, he⟩

private theorem density_algebra {x y E d ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy' : y ≤ 2) (hE : 0 < E) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (he : E ≤ y⁻¹ + d) (hl : |log x + log E| ≤ ε) : y - x ≤ 4 * d + 2 * ε := by
  have h₁ := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at h₁
  have h₂ := log_le_sub_one_of_pos (mul_pos hE hy)
  rw [log_mul hE.ne' hy.ne'] at h₂
  have h₃ := mul_le_mul_of_nonneg_right he hy.le
  rw [add_mul, inv_mul_cancel₀ hy.ne'] at h₃
  have h₄ : -(2 * d + ε) ≤ x / y - 1 := by
    linarith [(abs_le.mp hl).1, mul_le_mul_of_nonneg_left hy' hd]
  have h₅ := mul_le_mul_of_nonneg_right h₄ hy.le
  rw [sub_mul, div_mul_cancel₀ _ hy.ne'] at h₅
  linarith [mul_le_mul_of_nonneg_left hy' (show 0 ≤ 2 * d + ε by positivity)]

def farFactor (k B : ℝ) := 12 + 8 / (k * B) + 200 / (k * B) ^ 2

theorem wall_deficit (hw : Reflecting w a) (ho : Outgoing P)
    (hv : Reflecting v a) (hs : Outgoing Q)
    (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B)
    (hm : m = mass e t a) (hc : 6 * m ≤ a)
    (hh : 0 < h) (hh' : h ≤ 1 / 2) (hf : ∀ r ∈ Icc a B, h ≤ thermal e t r) :
    Q.N a - P.N a ≤ 4 * comparison h k B * (mass e t B - m) +
      farFactor k B * (mass e t B / B) := by
  have hb := ha.trans_le hab
  have hB := ht.trans hb
  have hP := ho.N_pos ht.le hk ha
  have hm₀ : 0 < m := hm.symm ▸ mass_pos e ht ha
  have hm₁ : m < a := by linarith
  have hQ := hs.N_pos hm₀.le hk hm₁
  have hQ' := Schwarzschild.density_le_two hv hs hm₀.le hm₁ hc hk
  have hM := mass_pos e ht hb
  have hΔ : m ≤ mass e t B := hm.trans_le (mass_mono e ht ha hb hab)
  have hΔ₀ := sub_nonneg.mpr hΔ
  have hδ := (δ_bounds e ht hb).1
  have hδ' : δ e t B ≤ 2 * (mass e t B / B) := by
    rw [mass, mul_div_cancel_left₀ _ hB.ne']
    exact (δ_bounds e ht hb).2.2.2.2
  have hcomp : 0 ≤ comparison h k B := by unfold comparison driveBound; positivity
  have hfar := mul_nonneg (show 0 ≤ 4 * comparison h k B by positivity) hΔ₀
  by_cases hsmall : 6 * δ e t B ≤ (k * B) ^ 2
  · have h₁ := compare_energy hw hv (thermal_speed e ht) (Schwarzschild.speed hm₀.le)
      hk ha hm₁ hab hh hΔ₀
      (fun r hr => ⟨hf r hr, hh'.trans (model_floor hm₁ hm₀.le hc hr.1)⟩)
      (fun _ hr => mass_gap ht ha hm hr)
    have h₂ := model_tail hv hs hm₀.le hk hm₁ hab
    obtain ⟨h₃, h₄⟩ := wave_tail hw ho ht hk ha hab hsmall
    have h₅ : k ^ 2 * w.freeEnergy B ≤ (Q.N a)⁻¹ +
        (comparison h k B * (mass e t B - m) + 3 * (mass e t B / B)) := by
      rw [mul_div_assoc] at h₂
      linarith [(abs_le.mp h₁).2, div_le_div_of_nonneg_right hΔ hB.le]
    refine (density_algebra hP hQ hQ' h₃ (by positivity) (by positivity) h₅ h₄).trans ?_
    have hl := div_le_div_of_nonneg_right hδ' (mul_pos hk hB).le
    have hu := div_le_div_of_nonneg_right hδ' (sq_nonneg (k * B))
    unfold farFactor
    simp only [div_eq_mul_inv] at hl hu ⊢
    linarith only [hl, hu]
  · have hu : 1 ≤ 12 * (mass e t B / B) / (k * B) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hl : 0 ≤ (12 + 8 / (k * B)) * (mass e t B / B) := by positivity
    unfold farFactor
    simp only [div_eq_mul_inv] at hu hl ⊢
    linarith only [hfar, hP, hQ', hu, hl]

end HawkingRadiation.Transfer.Far
