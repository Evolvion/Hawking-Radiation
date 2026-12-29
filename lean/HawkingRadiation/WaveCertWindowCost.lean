import HawkingRadiation.ProfileCertColdSpeed
import HawkingRadiation.SignColdWall
import HawkingRadiation.FiniteLayerBand

/-! # Integrated cost of shifting the two thermal window edges -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer HawkingRadiation.Uniform

/-- Physical frequency before changing back to thermal units. -/
def windowLow : ℝ := 1/2^21

def strip (e : Exterior) (a b : ℝ) :=
  ∫ k in Ioc a b, exteriorSpectrum e k * weight k

variable {e : Exterior} {k a b c : ℝ}

theorem scale_bounds (he : 0.056 ≤ e.τ) : horizonScale e ∈ Icc (1/250:ℝ) 1 := by
  rw [horizonScale]
  have hp : (0:ℝ) < 4*π := by positivity
  exact ⟨(le_div_iff₀ hp).mpr (by linarith only [he,pi_lt_d2]),
    (div_le_iff₀ hp).mpr (by linarith only [e.temperature.2,pi_gt_three])⟩

theorem cutoff_bounds (he : 0.056 ≤ e.τ) :
    windowLow / horizonScale e ∈ Icc windowLow (1/8000) := by
  have ht := horizonScale_pos e
  have hb := scale_bounds he
  refine ⟨(le_div_iff₀ ht).mpr (mul_le_of_le_one_right (by unfold windowLow; positivity) hb.2),
    (div_le_iff₀ ht).mpr ?_⟩
  unfold windowLow
  linarith only [hb.1]

theorem weight_quadratic (hk : 0 < k) : weight k ≤ k^2/5 := by
  have hp : Spectrum.p k ≤ k^2 := by
    rw [Spectrum.p,div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hk))]
    have h : k ≤ exp k-1 := by linarith only [add_one_le_exp k]
    rw [show k^3 = k^2*k by ring]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have he : 75 ≤ π^4 := (by norm_num : (75:ℝ) ≤ 3^4).trans
    (pow_le_pow_left₀ (by norm_num) pi_gt_three.le 4)
  rw [weight,div_le_iff₀ (by positivity)]
  linarith only [hp,mul_le_mul_of_nonneg_left he (sq_nonneg k)]

theorem exterior_D_bounds (e : Exterior) (hk : 0 < k) :
    exteriorSpectrum e k ∈ Ioc (0:ℝ) (1/(4*k^2*(horizonScale e)^2)) := by
  have ht := horizonScale_pos e
  obtain ⟨P,Q,ho,hi,v,hv,he⟩ := exteriorSpectrum_physical e k hk
  rw [he,← Response.value_eq ht hk]
  exact Response.value_bounds ho hi ht hk hv

theorem high_uniform (he : 0.056 ≤ e.τ) (hk : 0 < k) :
    exteriorSpectrum e k * weight k ≤ 3125 := by
  have ht := horizonScale_pos e
  have hh := exterior_D_bounds e hk
  refine (mul_le_mul hh.2 (weight_quadratic hk) (weight_pos hk).le
    (hh.1.le.trans hh.2)).trans ?_
  rw [show 1/(4*k^2*horizonScale e^2)*(k^2/5) = 1/(20*horizonScale e^2) by field_simp; norm_num]
  exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 20*(1/250)^2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (scale_bounds he).1 2)
      (by norm_num))).trans (by norm_num)

theorem low_uniform (he : 0.056 ≤ e.τ)
    (h : ColdSpeed (thermal e (horizonScale e)) (horizonScale e))
    (hk : 0 < k) (hc : k ≤ windowLow / horizonScale e) :
    exteriorSpectrum e k * weight k ≤ 9*(1/8000)^2 := by
  have ht := horizonScale_pos e
  have hm := (le_div_iff₀ ht).mp hc
  have hw : horizonScale e*k ≤ 1/1000000 := by
    rw [mul_comm]
    exact hm.trans (by norm_num [windowLow])
  obtain ⟨P,Q,ho,hi,v,hv,hd⟩ := exteriorSpectrum_physical e k hk
  rw [hd]
  have hD := h.D_upper ht hk (thermal_speed e ht) ho hi hw hv
  have hu := pow_le_pow_left₀ hk.le (hc.trans (cutoff_bounds he).2) 2
  exact (mul_le_mul hD (weight_quadratic hk) (weight_pos hk).le (by norm_num)).trans
    (by linarith only [hu])


theorem strip_join (e : Exterior) (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    strip e a c = strip e a b + strip e b c := by
  have hi := exteriorSpectrum_integrable e
  have hm {x y : ℝ} (hx : 0 ≤ x) : Ioc x y ⊆ Ioi 0 :=
    fun _ hk => hx.trans_lt hk.1
  unfold strip
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc]
  exact setIntegral_union (Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _)))
    measurableSet_Ioc (hi.mono_set (hm ha)) (hi.mono_set (hm (ha.trans hab)))

theorem strip_bound {u : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hu : ∀ k ∈ Ioc a b, exteriorSpectrum e k * weight k ≤ u) :
    strip e a b ∈ Icc (0:ℝ) ((b-a)*u) := by
  have hi := (exteriorSpectrum_integrable e).mono_set
    (show Ioc a b ⊆ Ioi 0 from fun _ hk => ha.trans_lt hk.1)
  unfold strip
  constructor
  · apply setIntegral_nonneg measurableSet_Ioc
    intro k hk
    have hh := ha.trans_lt hk.1
    exact mul_nonneg (exterior_D_bounds e hh).1.le (weight_pos hh).le
  refine (setIntegral_mono_on hi (g := fun _ => u)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
    measurableSet_Ioc hu).trans_eq ?_
  rw [setIntegral_const,volume_real_Ioc,max_eq_left (sub_nonneg.mpr hab),smul_eq_mul]

theorem low_strip (he : 0.056 ≤ e.τ)
    (h : ColdSpeed (thermal e (horizonScale e)) (horizonScale e))
    (ha : 0 ≤ a) (hl : a ≤ windowLow) :
    strip e a (windowLow/horizonScale e) ∈ Icc (0:ℝ) (2/10^11) := by
  have hm := cutoff_bounds he
  have hh := strip_bound (e := e) ha (hl.trans hm.1)
    (fun _ hk => low_uniform he h (ha.trans_lt hk.1) hk.2)
  exact ⟨hh.1,hh.2.trans (by linarith only [hm.2,ha])⟩

theorem high_strip (he : 0.056 ≤ e.τ) (hb : 0 ≤ b)
    (hc : c-b ∈ Icc (0:ℝ) (1/10^14)) :
    strip e b c ∈ Icc (0:ℝ) (4/10^11) := by
  have hh := strip_bound (e := e) hb (sub_nonneg.mp hc.1)
    (fun _ hk => high_uniform he (hb.trans_lt hk.1))
  exact ⟨hh.1,hh.2.trans (by linarith only [hc.2])⟩

end HawkingRadiation.WaveCert
