import HawkingRadiation.InnerShift

/-! # Exact energy balance and the two finite inner error integrals -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density

variable {e : Exterior} {t u k ρ π₀ m q δ x z s : ℝ} {r : ℝ → ℝ}

def phase (k r s : ℝ) := 4*r^3*sin (k*s)^2

def K (u k : ℝ) (r f : ℝ → ℝ) := ∫ s in Ioi u, phase k (r s) s * f s

def edge (ρ t k : ℝ) (p : ℝ → ℝ) :=
  ∫ x in Ioc (101/100) ρ, phase k x (t*p x)

def whole (ρ t u k : ℝ) (r f p : ℝ → ℝ) := K u k r f + edge ρ t k p

theorem sine_ramp (hk : k ∈ Ioc 0 q) (hq : 1 ≤ q) (hs : 0 ≤ s) :
    |sin (k*s)| ≤ q*ramp s := by
  unfold ramp
  rcases le_total 1 s with hw|hw
  · rw [min_eq_left hw,mul_one]; exact (abs_sin_le_one _).trans hq
  rw [min_eq_right hw]
  exact abs_sin_le_abs.trans ((abs_of_nonneg (mul_nonneg hk.1.le hs)).trans_le
    (mul_le_mul_of_nonneg_right hk.2 hs))

theorem phase_bound (h : Core e t u r) (hk : k ∈ Ioc 0 q) (hq : 1 ≤ q) (hs : u ≤ s) :
    phase k (r s) s ∈ Icc 0 (5*q^2*Density.weight s) := by
  have hr := h.region _ hs
  have hp := zero_lt_one.trans hr.1
  have hz := (h.start.1.trans_le hs).le
  have hh := pow_le_pow_left₀ (abs_nonneg _) (sine_ramp hk hq hz) 2
  rw [sq_abs,mul_pow,ramp_sq hz] at hh
  unfold phase
  refine ⟨by positivity,?_⟩
  have hi : 4*r s^3 ≤ 5 := by linarith only [pow_le_pow_left₀ hp.le hr.2 3]
  exact (mul_le_mul hi hh (sq_nonneg _) (by norm_num)).trans_eq (by ring)

theorem K_integrable (h : Core e t u r) (hk : 0 < k) :
    IntegrableOn (fun s => phase k (r s) s * speed e t r s) (Ioi u) := by
  have hc : ContinuousOn (fun s => phase k (r s) s) (Ici u) := by
    have := h.cont
    unfold phase
    fun_prop
  refine Integrable.mono' ((weighted_integrable h).const_mul (5*(1+k)^2))
    (((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul
      (h.exact_mass le_rfl).1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := h.speed_pos (le_of_lt hs)
  have hh := phase_bound h (q := 1+k) ⟨hk,by linarith⟩ (by linarith) (le_of_lt hs)
  rw [norm_of_nonneg (mul_nonneg hh.1 hp.le)]
  exact (mul_le_mul_of_nonneg_right hh.2 hp.le).trans_eq (by ring)

theorem K_bounds (h : Core e t u r) (hk : k ∈ Ioc 0 q) (hq : 1 ≤ q) :
    K u k r (speed e t r) ∈ Icc 0 (5*q^2*budget u (speed e t r)) := by
  constructor
  · exact setIntegral_nonneg measurableSet_Ioi fun _ hs =>
      mul_nonneg (phase_bound h hk hq (le_of_lt hs)).1 (h.speed_pos (le_of_lt hs)).le
  unfold budget
  rw [← integral_const_mul]
  apply setIntegral_mono_on (K_integrable h hk.1)
    ((weighted_integrable h).const_mul _) measurableSet_Ioi
  intro s hs
  exact (mul_le_mul_of_nonneg_right (phase_bound h hk hq (le_of_lt hs)).2
    (h.speed_pos (le_of_lt hs)).le).trans_eq (by ring)

namespace Row

variable (w : Row e t k ρ m)

def reg (r : ℝ → ℝ) (a s : ℝ) := regular k a (r s) (w.V (r s)) s
def trans (r : ℝ → ℝ) (a s : ℝ) := translated k a (r s) (w.V (r s)) s

def mainError (u : ℝ) (r f : ℝ → ℝ) (a : ℝ) := ∫ s in Ioi u, w.reg r a s * f s
def shiftError (u : ℝ) (r f : ℝ → ℝ) (a : ℝ) := ∫ s in Ioi u, w.trans r a s * f s
def edgeCost := ∫ x in Ioc (101/100) ρ, 4*x^3*w.V x^2

theorem energy_eq (h : Core e t u r) (hs : u ≤ s) :
    (∫ z in Ioc u s, 4*r z^3*w.V (r z)^2 * speed e t r z) = w.E (101/100)-w.E (r s) := by
  have hc : ContinuousOn (fun x => 4*x^3*w.V x^2) (Ioi 1) :=
    (continuousOn_const.mul (continuousOn_id.pow 3)).mul
      ((show ContinuousOn w.V (Ioi 1) from fun _ hx =>
        (w.dV _ hx).continuousAt.continuousWithinAt).pow 2)
  have hr := h.region s hs
  rw [change (f := fun x => 4*x^3*w.V x^2) h le_rfl hs hc,h.top]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.2
    (fun _ hx => (w.dE (hr.1.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun _ hx => w.dE (hr.1.trans hx.1))
    ((hc.mono (fun _ hx => hr.1.trans_le hx.1)).intervalIntegrable_of_Icc hr.2)

theorem edgeCost_eq (hρ : 101/100 ≤ ρ) :
    w.edgeCost = w.E ρ - w.E (101/100) := by
  have hx : (1:ℝ) < 101/100 := by norm_num
  have hc : ContinuousOn (fun x => 4*x^3*w.V x^2) (Icc (101/100) ρ) :=
    (continuousOn_const.mul (continuousOn_id.pow 3)).mul
      ((show ContinuousOn w.V (Icc (101/100) ρ) from fun _ hz =>
        (w.dV _ (hx.trans_le hz.1)).continuousAt.continuousWithinAt).pow 2)
  rw [edgeCost,← intervalIntegral.integral_of_le hρ]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ
    (fun _ hz => (w.dE (hx.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun _ hz => w.dE (hx.trans hz.1)) (hc.intervalIntegrable_of_Icc hρ)

end Row

namespace Setup

variable (h : Setup e t u k ρ π₀ m q δ r) (w : Row e t k ρ m)
include h

theorem reg_integrable :
    IntegrableOn (fun s => w.reg r (m-k*t*π₀) s * speed e t r s) (Ioi u) := by
  have hc : ContinuousOn (w.reg r (m-k*t*π₀)) (Ici u) := by
    have := h.core.cont
    have := h.cv w
    unfold Row.reg regular
    fun_prop
  refine Integrable.mono' ((weighted_integrable h.core).const_mul (12080*q^14*t))
    (((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul
      (h.core.exact_mass le_rfl).1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := h.core.speed_pos (le_of_lt hs)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right (h.regular_bound w (le_of_lt hs)) hp.le).trans_eq (by ring)

theorem shift_integrable :
    IntegrableOn (fun s => w.trans r (m-k*t*π₀) s * speed e t r s) (Ioi u) := by
  have hc : ContinuousOn (w.trans r (m-k*t*π₀)) (Ici u) := by
    have := h.core.cont
    have := h.cv w
    unfold Row.trans translated
    fun_prop
  refine Integrable.mono' ((ramp_integrable h.core).const_mul (40*q^3*|m-k*t*π₀|))
    (((hc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi).mul
      (h.core.exact_mass le_rfl).1.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hp := h.core.speed_pos (le_of_lt hs)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hp]
  exact (mul_le_mul_of_nonneg_right (h.translated_bound w (le_of_lt hs)) hp.le).trans_eq (by ring)

theorem main_bound :
    |w.mainError u r (speed e t r) (m-k*t*π₀)| ≤ 12080*q^15*t^2 := by
  have hp := h.pos
  have ht := h.core.pos
  rw [Row.mainError,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((weighted_integrable h.core).const_mul (12080*q^14*t)) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hh := h.core.speed_pos (le_of_lt hs)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hh]
    exact (mul_le_mul_of_nonneg_right (h.regular_bound w (le_of_lt hs)) hh.le).trans_eq (by ring)
  rw [integral_const_mul,← budget]
  exact (mul_le_mul_of_nonneg_left h.cost (by positivity : 0 ≤ 12080*q^14*t)).trans_eq (by ring)

theorem shift_bound :
    |w.shiftError u r (speed e t r) (m-k*t*π₀)| ≤ 40*q^3*|m-k*t*π₀| * first u (speed e t r) := by
  rw [Row.shiftError,← Real.norm_eq_abs,first,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((ramp_integrable h.core).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hh := h.core.speed_pos (le_of_lt hs)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hh]
  exact (mul_le_mul_of_nonneg_right (h.translated_bound w (le_of_lt hs)) hh.le).trans_eq (by ring)

theorem balance {L : ℝ} (hl : Tendsto w.E (𝓝[>] 1) (𝓝 L)) :
    w.E ρ - L = w.edgeCost + K u k r (speed e t r) +
      w.mainError u r (speed e t r) (m-k*t*π₀) + w.shiftError u r (speed e t r) (m-k*t*π₀) := by
  have hK := K_integrable h.core h.freq.1
  have h₁ := h.reg_integrable w
  have h₂ := h.shift_integrable w
  let f (z : ℝ) := 4*r z^3*w.V (r z)^2 * speed e t r z
  have hh : f = fun z => Inner.phase k (r z) z * speed e t r z +
      w.reg r (m-k*t*π₀) z * speed e t r z + w.trans r (m-k*t*π₀) z * speed e t r z := by
    funext z
    unfold f Inner.phase Row.reg Row.trans regular translated
    ring
  have hi : IntegrableOn f (Ioi u) := by rw [hh]; exact (hK.add h₁).add h₂
  have hr : Tendsto r atTop (𝓝[>] 1) := tendsto_nhdsWithin_iff.mpr ⟨h.core.horizon,
    (eventually_ge_atTop u).mono fun _ hz => (h.core.region _ hz).1⟩
  have he : (∫ z in Ioi u, f z) = w.E (101/100) - L := by
    apply tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi u hi tendsto_id)
    apply (tendsto_const_nhds.sub (hl.comp hr)).congr'
    filter_upwards [eventually_ge_atTop u] with s hs
    rw [id_eq,intervalIntegral.integral_of_le hs]
    exact (w.energy_eq h.core hs).symm
  have hm : IntegrableOn (fun z => Inner.phase k (r z) z * speed e t r z +
      w.reg r (m-k*t*π₀) z * speed e t r z) (Ioi u) := hK.add h₁
  rw [hh,integral_add hm h₂,integral_add hK h₁] at he
  rw [w.edgeCost_eq h.wall_le]
  unfold K Row.mainError Row.shiftError
  linarith only [he]

end Setup

theorem Setup.shift_lower (h : Setup e t u k ρ 0 m q δ r) (w : Row e t k ρ m)
    (hm : -(q^3*t^2) ≤ m) :
    -(3100*q^15*t^2) ≤ w.shiftError u r (speed e t r) (m-k*t*0) := by
  have hp := h.pos
  have ht := h.core.pos
  unfold Row.shiftError
  refine le_trans ?_ (setIntegral_mono_on ((weighted_integrable h.core).const_mul (-(3100*q^14*t)))
    (h.shift_integrable w) measurableSet_Ioi ?_)
  · rw [integral_const_mul,← budget]
    linarith only [mul_le_mul_of_nonneg_left h.cost (show 0 ≤ q^14*t by positivity)]
  intro s hs
  rw [mul_zero,sub_zero]
  have hi := mul_le_mul_of_nonneg_right (h.translated_lower w (le_of_lt hs) hm)
    (h.core.speed_pos (le_of_lt hs)).le
  unfold Row.trans
  linarith only [hi]

end HawkingRadiation.Inner
