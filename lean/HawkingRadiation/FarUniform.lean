import HawkingRadiation.Far

/-!
# Locally uniform comparison of the reflecting spectra

The disk estimate supplies the missing upper bound for the true density
away from the frequency endpoints. In conjunction with both directions
of the log-energy estimate this gives uniform o(t) error on compact bands.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

namespace Transfer.Far

variable {e : Exterior} {k a t m B h : ℝ} {w : Wave (thermal e t) k (Ioi t)}
  {P : Solution (thermal e t) k (Ioi t)}
  {v : Wave (schwarzschild m) k (Ioi m)}
  {Q : Solution (schwarzschild m) k (Ioi m)}

open Schwarzschild in
theorem model_tail_reverse (hv : Reflecting v a) (ho : Outgoing Q) (hm : 0 ≤ m)
    (hk : 0 < k) (ha : m < a) (hs : 6 * m ≤ a) (hab : a ≤ B) :
    (Q.N a)⁻¹ ≤ k ^ 2 * v.freeEnergy B + 3 * m / B := by
  have he : AntitoneOn (adjusted v) (Ici a) := by
    apply anti_of_deriv (convex_Ici a)
    intro x hx
    exact ⟨_, dadjusted v hm hk (ha.trans_le hx),
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hm)
        (weight_nonneg v hv hm ha (by linarith) hx)⟩
  have hu : (Q.N a)⁻¹ - 1 ≤ adjusted v B := by
    apply le_of_tendsto (adjusted_tendsto v hv ho hm ha)
    filter_upwards [eventually_ge_atTop B] with x hx using he hab (hab.trans hx) hx
  have hB := (hm.trans_lt ha).trans_le hab
  have h₁ : m * schwarzschild m B / B * (1 - v.u B ^ 2) ≤ m / B := by
    have hg := (speed hm).pos (ha.trans_le hab)
    refine (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (sq_nonneg _))).trans ?_
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right hm ((speed hm).le (ha.trans_le hab))) hB.le
  unfold adjusted at hu
  rw [schwarzschild] at hu h₁
  rw [mul_div_assoc]
  nlinarith only [hu, h₁, sq_nonneg (m / B)]

private theorem upper_density {x y E d ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hy' : y ≤ 2) (hE : 0 < E) (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (he : y⁻¹ ≤ E + d) (hl : |log x + log E| ≤ ε) :
    x - y ≤ x * (2 * d + ε) := by
  rcases le_total 1 ε with h | h
  · linarith [mul_le_mul_of_nonneg_left h hx.le, mul_nonneg hx.le hd]
  have h₁ := log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hx hE))
  rw [log_inv, log_mul hx.ne' hE.ne'] at h₁
  have h₂ : 1 - ε ≤ (x * E)⁻¹ := by linarith [(abs_le.mp hl).2]
  have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_pos hx hE).le
  rw [inv_mul_cancel₀ (mul_pos hx hE).ne'] at h₃
  have h₄ := mul_le_mul_of_nonneg_left he hy.le
  rw [mul_inv_cancel₀ hy.ne'] at h₄
  have h₅ : 1 - 2 * d ≤ y * E := by linarith [mul_le_mul_of_nonneg_right hy' hd]
  linarith only [mul_le_mul_of_nonneg_left h₅ (mul_nonneg (sub_nonneg.mpr h) hx.le),
    mul_le_mul_of_nonneg_right h₃ hy.le, mul_nonneg (mul_nonneg hx.le hd) hε]

theorem absolute_of_bound (hw : Reflecting w a) (ho : Outgoing P)
    (hv : Reflecting v a) (hs : Outgoing Q)
    (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B)
    (hm : m = Far.mass e t a) (hc : 6 * m ≤ a)
    (hh : 0 < h) (hh' : h ≤ 1 / 2) (hf : ∀ r ∈ Icc a B, h ≤ thermal e t r)
    (hP' : P.N a ≤ diskBound h) :
    |P.N a - Q.N a| ≤ (1 + diskBound h) *
      (4 * comparison h k B * (Far.mass e t B - m) +
        farFactor k B * (Far.mass e t B / B)) := by
  have hb := ha.trans_le hab
  have hB := ht.trans hb
  have hP := ho.N_pos ht.le hk ha
  have hm₀ : 0 < m := hm.symm ▸ mass_pos e ht ha
  have hm₁ : m < a := by linarith
  have hQ := hs.N_pos hm₀.le hk hm₁
  have hQ' := Schwarzschild.density_le_two hv hs hm₀.le hm₁ hc hk
  have hM := mass_pos e ht hb
  have hΔ : m ≤ Far.mass e t B := hm.trans_le (mass_mono e ht ha hb hab)
  have hΔ₀ := sub_nonneg.mpr hΔ
  have hδ := (δ_bounds e ht hb).1
  have hδ' : δ e t B ≤ 2 * (Far.mass e t B / B) := by
    rw [Far.mass, mul_div_cancel_left₀ _ hB.ne']
    exact (δ_bounds e ht hb).2.2.2.2
  have hcomp := comparison_nonneg hk hB hh
  have hfar := farFactor_nonneg hk hB
  have ht₀ := mul_nonneg (show 0 ≤ 4 * comparison h k B by positivity) hΔ₀
  have hcap : 0 ≤ 4 * comparison h k B * (Far.mass e t B - m) +
      farFactor k B * (Far.mass e t B / B) := by positivity
  rw [abs_le]
  constructor
  · have hl := Far.wall_deficit hw ho hv hs ht hk ha hab hm hc hh hh' hf
    linarith [mul_nonneg (hP.le.trans hP') hcap]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show P.N a ≤ 1 + diskBound h by linarith) hcap)
  by_cases hsmall : 6 * δ e t B ≤ (k * B) ^ 2
  · have h₁ := compare_energy hw hv (thermal_speed e ht) (Schwarzschild.speed hm₀.le)
      hk ha hm₁ hab hh hΔ₀
      (fun r hr => ⟨hf r hr, hh'.trans (model_floor hm₁ hm₀.le hc hr.1)⟩)
      (fun _ hr => mass_gap ht ha hm hr)
    have h₂ := model_tail_reverse hv hs hm₀.le hk hm₁ hc hab
    obtain ⟨h₃, h₄⟩ := wave_tail hw ho ht hk ha hab hsmall
    have h₅ : (Q.N a)⁻¹ ≤ k ^ 2 * w.freeEnergy B +
        (comparison h k B * (Far.mass e t B - m) + 3 * (Far.mass e t B / B)) := by
      rw [mul_div_assoc] at h₂
      linarith [(abs_le.mp h₁).1, div_le_div_of_nonneg_right hΔ hB.le]
    refine (upper_density hP hQ hQ' h₃ (by positivity) (by positivity) h₅ h₄).trans
      (mul_le_mul_of_nonneg_left ?_ hP.le)
    have hl := div_le_div_of_nonneg_right hδ' (mul_pos hk hB).le
    have hu := div_le_div_of_nonneg_right hδ' (sq_nonneg (k * B))
    have hm' := div_nonneg hM.le hB.le
    have hl' := div_nonneg hδ.le (mul_pos hk hB).le
    have hu' := div_nonneg hδ.le (sq_nonneg (k * B))
    unfold farFactor
    simp only [div_eq_mul_inv] at hl hu hm' hl' hu' ⊢
    linarith only [hl, hu, hm', hl', hu', ht₀]
  · refine (sub_le_self _ hQ.le).trans (le_mul_of_one_le_right hP.le ?_)
    have hu : 1 ≤ 12 * (Far.mass e t B / B) / (k * B) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have hl : 0 ≤ (12 + 8 / (k * B)) * (Far.mass e t B / B) := by positivity
    unfold farFactor
    simp only [div_eq_mul_inv] at hu hl ⊢
    linarith only [ht₀, hu, hl]

theorem wall_absolute (hw : Reflecting w a) (ho : Outgoing P)
    (hv : Reflecting v a) (hs : Outgoing Q)
    (ht : 0 < t) (hk : 0 < k) (ha : t < a) (hab : a ≤ B)
    (hm : m = Far.mass e t a) (hc : 6 * m ≤ a)
    (hh : 0 < h) (hh' : h ≤ 1 / 2) (hf : ∀ r ∈ Icc a B, h ≤ thermal e t r)
    (hka : k * a ≤ h) (hkb : h ≤ k * B) :
    |P.N a - Q.N a| ≤ (1 + diskBound h) *
      (4 * comparison h k B * (Far.mass e t B - m) +
        farFactor k B * (Far.mass e t B / B)) := by
  have hP' : P.N a ≤ diskBound h := by
    have h₁ : a ≤ h / k := (le_div_iff₀ hk).mpr (by linarith)
    have h₂ : h / k ≤ B := (div_le_iff₀ hk).mpr (by linarith)
    exact ho.density_at_cut hw (thermal_speed e ht) hk ha h₁ hh
      (fun r hr => hf r ⟨hr.1, hr.2.trans h₂⟩) (mul_div_cancel₀ _ hk.ne')
  exact absolute_of_bound hw ho hv hs ht hk ha hab hm hc hh hh' hf hP'

theorem comparison_mono {l : ℝ} (hh : 0 < h) (hb : 0 < B) (hk : 0 < k) (hl : k ≤ l) :
    comparison h k B ≤ comparison h l B := by
  have hl₀ := hk.trans_le hl
  unfold comparison driveBound
  gcongr

theorem farFactor_anti {l : ℝ} (hb : 0 < B) (hk : 0 < k) (hl : k ≤ l) :
    farFactor l B ≤ farFactor k B := by
  unfold farFactor
  gcongr

end Transfer.Far

open Transfer.Far

namespace Comparison

variable {e : ℕ → Exterior} {t d ρ : ℕ → ℝ} {D N Ns R : ℕ → ℝ → ℝ} {A μ h B k : ℝ}
  (c : Comparison e t d ρ R D N Ns A μ)

include c

theorem wall_absolute (hk : 0 < k) (hh : 0 < h) (hh' : h ≤ 1 / 2)
    (n : ℕ) (ha : t n * ρ n ≤ B)
    (hf : ∀ r ∈ Icc (t n * ρ n) B, h ≤ thermal (e n) (t n) r)
    (hka : k * (t n * ρ n) ≤ h) (hkb : h ≤ k * B) :
    |(N n k - Ns n k) / t n| ≤ (1 + diskBound h) *
      (4 * comparison h k B * ((e n).Mg (B / t n) - (e n).Mg (ρ n)) +
        farFactor k B * ((e n).Mg (B / t n) / B)) := by
  obtain ⟨P, _, w, ho, _, hw, _, hn⟩ := c.waves.data n k hk
  obtain ⟨sol⟩ := c.model.solutions n k hk
  have ht := c.scales.positive n
  have he : t n * (e n).Mg (ρ n) = Far.mass (e n) (t n) (t n * ρ n) := by
    rw [Far.mass_eq _ ht, mul_div_cancel_left₀ _ ht.ne']
  have h₁ := Far.wall_absolute hw ho sol.reflecting sol.outgoing ht hk (c.scales.inside n)
    ha he (c.model.gap n) hh hh' hf hka hkb
  rw [Far.mass_eq _ ht, sol.density, ← hn] at h₁
  rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
  exact h₁.trans_eq (by ring)

/-- Uniform comparison on an arbitrary fixed compact band of positive
frequencies. Only the pointwise visible-mass condition is needed. -/
theorem exterior_uniform (hm : VisibleMass e t μ) {l u : ℝ} (hl : 0 < l) (hu : l ≤ u) :
    TendstoUniformlyOn (fun n k => (N n k - Ns n k) / t n) (fun _ => 0) atTop (Icc l u) := by
  have hu₀ := hl.trans_le hu
  obtain ⟨d₀, hd₀, hf⟩ := c.scales.floor
  let h := min d₀ (1 / 2)
  have hh : 0 < h := lt_min hd₀ (by norm_num)
  have hh' : h ≤ 1 / 2 := min_le_right _ _
  have he := thermal_floor_extend (fun n => c.scales.positive n) (fun n => c.scales.inside n)
    zero_lt_one c.scales.flat hf
  have hp : 0 < 1 + diskBound h := by unfold diskBound; positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hv := (far_vanish l μ).const_mul (1 + diskBound h)
  rw [mul_zero] at hv
  obtain ⟨b, hb, hε'⟩ := ((eventually_gt_atTop (h/l)).and (hv.eventually_lt_const hε)).exists
  have hb₀ := (div_pos hh hl).trans hb
  have hl' := ((((hm b hb₀).sub c.model.limit).const_mul (4 * comparison h u b)).add
    (((hm b hb₀).div_const b).const_mul (farFactor l b))).const_mul (1 + diskBound h)
  rw [sub_self, mul_zero, zero_add] at hl'
  filter_upwards [he b hb₀, c.model.radius.eventually_lt_const hb₀,
    c.model.radius.eventually_lt_const (div_pos hh hu₀), hl'.eventually_lt_const hε']
    with n hn ha h₀ h'
  intro k hk
  have hk₀ := hl.trans_le hk.1
  have ht := c.scales.positive n
  have ha₀ := ht.trans (c.scales.inside n)
  have hka : k * (t n * ρ n) ≤ h := by
    refine (mul_le_mul_of_nonneg_right hk.2 ha₀.le).trans ?_
    linarith [(lt_div_iff₀ hu₀).mp h₀]
  have hkb : h ≤ k * b := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hk.1 hb₀.le)
    linarith [(div_lt_iff₀ hl).mp hb]
  have hbound := c.wall_absolute hk₀ hh hh' n ha.le hn hka hkb
  have h₁ := (one_lt_div ht).mpr (c.scales.inside n)
  rw [mul_div_cancel_left₀ _ ht.ne'] at h₁
  have h₂ : ρ n ≤ b / t n := (le_div_iff₀ ht).mpr (by linarith)
  have h₃ := (e n).optical_mass_mono h₁.le (h₁.le.trans h₂) h₂
  have h₄ := (c.model.mass n).trans_le h₃
  rw [Real.dist_eq, zero_sub, abs_neg]
  refine hbound.trans_lt (lt_of_le_of_lt ?_ h')
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (comparison_mono hh hb₀ hk₀ hk.2) (by norm_num)) (sub_nonneg.mpr h₃))
    (mul_le_mul_of_nonneg_right (farFactor_anti hb₀ hl hk.1)
      (div_nonneg h₄.le hb₀.le))) hp.le

end Comparison

end HawkingRadiation
