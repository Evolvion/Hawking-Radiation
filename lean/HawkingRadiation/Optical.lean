import HawkingRadiation.Throat

/-! # Comparison of the radial density in inward optical length

The substitution T=(√(β²+4aX)−β)/(√(β²+4aX)+β) turns the scalar
comparison into monotonicity of T times an exponential. No sign
assumption on the derivative of the radial speed is needed.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

namespace Optical

variable {β a x s b : ℝ} {X : ℝ → ℝ}

def root (β a x : ℝ) : ℝ := √(β^2 + 4*a*x)
def ratio (β a x : ℝ) : ℝ := (root β a x - β) / (root β a x + β)
def profile (β a z : ℝ) := β^2 / a * (z / (1 - z)^2)

theorem root_sq (ha : 0 < a) (hx : 0 < x) :
    root β a x ^ 2 = β ^ 2 + 4*a*x := sq_sqrt (by positivity)

theorem root_gt (hb : 0 < β) (ha : 0 < a) (hx : 0 < x) :
    β < root β a x := by
  have hp := mul_pos (mul_pos (by norm_num : (0:ℝ) < 4) ha) hx
  have hs : 0 ≤ root β a x := sqrt_nonneg _
  nlinarith [root_sq (β := β) ha hx]

theorem ratio_mem (hb : 0 < β) (ha : 0 < a) (hx : 0 < x) :
    ratio β a x ∈ Ioo (0:ℝ) 1 := by
  have hr := root_gt hb ha hx
  have hp : 0 < root β a x + β := by linarith
  exact ⟨div_pos (by linarith) hp, (div_lt_one hp).mpr (by linarith)⟩

theorem profile_ratio (hb : 0 < β) (ha : 0 < a) (hx : 0 < x) :
    profile β a (ratio β a x) = x := by
  have hr := root_gt hb ha hx
  have hp : 0 < root β a x + β := by linarith
  have hsub : 1 - ratio β a x = 2*β/(root β a x + β) := by
    unfold ratio
    field_simp
    ring
  rw [profile, hsub, ratio]
  field_simp
  nlinarith [root_sq (β := β) ha hx]

theorem profile_mono (hb : 0 < β) (ha : 0 < a) : StrictMonoOn (profile β a) (Ioo 0 1) := by
  intro u hu v hv huv
  have hu' := sub_pos.mpr hu.2
  have hv' := sub_pos.mpr hv.2
  apply mul_lt_mul_of_pos_left _ (by positivity : 0 < β^2/a)
  exact (div_lt_div_of_pos_right huv (sq_pos_of_pos hu')).trans_le
    (div_le_div_of_nonneg_left hv.1.le (sq_pos_of_pos hv')
      (pow_le_pow_left₀ hv'.le (sub_le_sub_left huv.le 1) 2))

theorem ratio_deriv (hb : 0 < β) (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (ratio β a) (ratio β a x * β / (x * root β a x)) x := by
  have hr := root_gt hb ha hx
  have hs : 0 < root β a x := hb.trans hr
  have hp : 0 < root β a x + β := by linarith
  have hd : HasDerivAt (root β a) (4*a*1/(2 * root β a x)) x :=
    (((hasDerivAt_id' x).const_mul (4*a)).const_add (β^2)).sqrt (by positivity)
  apply ((hd.sub_const β).fun_div (hd.add_const β) hp.ne').congr_deriv
  unfold ratio
  field_simp
  nlinarith [root_sq (β := β) ha hx]

/-- Comparison from any finite positive initial value. -/
theorem density_comparison (hb : 0 < β) (ha : 0 < a) (hs : 0 ≤ s)
    (hX : ∀ u ∈ Icc 0 s, 0 < X u) (hc : ContinuousOn X (Icc 0 s))
    (hD : ∀ u ∈ Ioo 0 s, ∃ d, HasDerivAt X d u ∧ -X u*b*root β a (X u) ≤ d) :
    profile β a (ratio β a (X 0) * exp (-(β*b*s))) ≤ X s := by
  let T (u : ℝ) := ratio β a (X u) * exp (β*b*u)
  have ht : ContinuousOn T (Icc 0 s) := by
    intro u hu
    exact ((ratio_deriv hb ha (hX u hu)).continuousAt.comp_continuousWithinAt (hc u hu)).mul
      (by fun_prop)
  have hm : MonotoneOn T (Icc 0 s) := by
    have dT (u : ℝ) (hu : u ∈ interior (Icc 0 s)) : ∃ d, HasDerivAt T d u ∧ 0 ≤ d := by
      rw [interior_Icc] at hu
      obtain ⟨d,hder,hlo⟩ := hD u hu
      have hx := hX u (Ioo_subset_Icc_self hu)
      have hr := (ratio_mem hb ha hx).1
      have hp := hb.trans (root_gt hb ha hx)
      have hr' := (ratio_deriv hb ha hx).comp u hder
      refine ⟨_, hr'.fun_mul ((hasDerivAt_id' u).const_mul (β*b)).exp, ?_⟩
      simp only [Function.comp_apply]
      have hpos := mul_nonneg (mul_nonneg (mul_nonneg hr.le hb.le)
        (exp_pos (β*b*u)).le) (sub_nonneg.mpr hlo)
      field_simp
      linarith only [hpos]
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ht
    · exact fun u hu => (dT u hu).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro u hu
      obtain ⟨d,hd,hpos⟩ := dT u hu
      exact hd.deriv.symm ▸ hpos
  have h : ratio β a (X 0) * exp (-(β*b*s)) ≤ ratio β a (X s) := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    simpa [T] using hm (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
  have hms := ratio_mem hb ha (hX _ (right_mem_Icc.mpr hs))
  have hz : 0 < ratio β a (X 0) := (ratio_mem hb ha (hX _ (left_mem_Icc.mpr hs))).1
  exact ((profile_mono hb ha).monotoneOn ⟨mul_pos hz (exp_pos _),h.trans_lt hms.2⟩
    hms h).trans_eq (profile_ratio hb ha (hX _ (right_mem_Icc.mpr hs)))

end Optical

namespace Exterior

open Optical

/-- A radius parameterized by inward optical distance from d. -/
structure Inward (e : Exterior) (t d s : ℝ) (R : ℝ → ℝ) : Prop where
  positive : 0 < t
  start : R 0 = d
  cont : ContinuousOn R (Icc 0 s)
  region : ∀ u ∈ Icc 0 s, R u ∈ Ioc 1 d
  derivative : ∀ u ∈ Ioo 0 s, HasDerivAt R (-e.g (R u) / t) u

variable {e : Exterior} {t d s β r : ℝ} {R : ℝ → ℝ}

def density (e : Exterior) (t d r : ℝ) : ℝ := e.potential r / (t ^ 2 * e.A d)

theorem density_bounds (e : Exterior) (ht : 0 < t) (hr : r ∈ Ioc 1 d) :
    0 < e.density t d r ∧ e.density t d r ≤ e.g r / t ^ 2 := by
  have ha := e.A_pos hr.1.le
  have hd := e.A_pos (hr.1.le.trans hr.2)
  have hg := (e.speed_bounds hr.1).1
  unfold density potential
  refine ⟨by positivity, ?_⟩
  have hm := e.lapse_mono (mem_Ici.mpr hr.1.le) (mem_Ici.mpr (hr.1.le.trans hr.2)) hr.2
  field_simp
  exact hm

theorem forcing_bound (e : Exterior) (ht : 0 < t) (hr : r ∈ Ioc 1 d)
    (hβ : e.τ = β * t) :
    (e.j r - 6 * e.g r) / (r * t) ≤
      d ^ 2 * root β (d ^ 6 * e.A d) (e.density t d r) := by
  have hr0 : 0 < r := by linarith [hr.1]
  have hd := e.A_pos (hr.1.le.trans hr.2)
  have hp := e.potential_nonneg hr.1.le
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0.le hr.2 6) hp
  have h₂ : e.τ^2 + 4*r^6*e.potential r ≤
      t^2 * (β^2 + 4*(d^6*e.A d)*e.density t d r) := by
    rw [hβ, density]
    field_simp
    linarith
  have h₃ := sqrt_le_sqrt h₂
  rw [sqrt_mul (sq_nonneg _), sqrt_sq ht.le] at h₃
  have h₄ := (e.j_bound hr.1.le).trans (mul_le_mul_of_nonneg_left h₃ (by positivity))
  have hg := (e.speed_bounds hr.1).1
  have h₅ := pow_le_pow_left₀ hr0.le hr.2 2
  rw [div_le_iff₀ (by positivity : 0 < r*t), root]
  have h₆ := mul_le_mul_of_nonneg_right h₅ (show 0 ≤
      r*t*√(β^2+4*(d^6*e.A d)*e.density t d r) by positivity)
  linarith only [h₄, h₆, hg]

theorem Inward.density_lower (h : Inward e t d s R) (hs : 0 ≤ s)
    (hb : 0 < β) (hβ : e.τ = β * t) :
    profile β (d ^ 6 * e.A d)
      (ratio β (d ^ 6 * e.A d) (e.g d / t ^ 2) * exp (-(β*d^2*s))) ≤
      e.density t d (R s) := by
  let X (u : ℝ) := e.density t d (R u)
  have hd : 1 < d := (h.region 0 (left_mem_Icc.mpr hs)).1.trans_le
    (h.region 0 (left_mem_Icc.mpr hs)).2
  have hd₀ := zero_lt_one.trans hd
  have ha := e.A_pos hd.le
  have ht := h.positive
  have hstart : X 0 = e.g d / t^2 := by
    unfold X
    rw [h.start, density, potential]
    field_simp
  rw [← hstart]
  have hx : ∀ u ∈ Icc 0 s, 0 < X u :=
    fun u hu => (e.density_bounds ht (h.region u hu)).1
  have hcon : ContinuousOn X (Icc 0 s) := by
    have hc : ContinuousOn e.potential (Ici 1) := e.cA.mul (e.cA.mul e.cf)
    exact (hc.comp h.cont fun u hu => (h.region u hu).1.le).div_const _
  apply density_comparison hb (by positivity : 0 < d^6*e.A d) hs hx hcon
  intro u hu
  have hv := h.region u (Ioo_subset_Icc_self hu)
  have hr0 : 0 < R u := zero_lt_one.trans hv.1
  have hder : HasDerivAt X (-X u * ((e.j (R u) - 6 * e.g (R u)) / (R u * t))) u := by
    apply (((e.dpotential hv.1).comp u (h.derivative u hu)).div_const (t^2*e.A d)).congr_deriv
    unfold X density potential
    field_simp
  refine ⟨_, hder, ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonpos_left (e.forcing_bound ht hv hβ) (neg_nonpos.mpr
    (hx u (Ioo_subset_Icc_self hu)).le)

theorem Inward.optical_lower (h : Inward e t d s R) (hs : 0 ≤ s)
    (hb : 0 < β) (hβ : e.τ = β * t) :
    profile β (d ^ 6 * e.A d)
      (ratio β (d ^ 6 * e.A d) (e.g d / t ^ 2) * exp (-(β*d^2*s))) ≤
      e.g (R s) / t ^ 2 :=
  (h.density_lower hs hb hβ).trans
    (e.density_bounds h.positive (h.region s (right_mem_Icc.mpr hs))).2

end Exterior
end HawkingRadiation
