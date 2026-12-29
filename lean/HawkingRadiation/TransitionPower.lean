import HawkingRadiation.TransitionAverage
import HawkingRadiation.LeadingCanonical

/-! # The exact optical response for two physical exteriors -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

namespace Modes
variable (M : Modes g t) (N : Modes h t)

theorem power_identity {D J : ℝ → ℝ} (hd : PhysicalSpectrum g t D) (hj : PhysicalSpectrum h t J)
    (hi : FinitePower D) (hl : FinitePower J)
    {E : ℝ} (he : 0 ≤ E) (hv : ∀ x, t < x → |1/h x - 1/g x| ≤ E/x) :
    luminosity J - luminosity D = ∫ x in Ioi t, (1/h x - 1/g x) * M.mean N x := by
  rw [luminosity_integral,luminosity_integral,← integral_sub hl hi]
  let F (k x : ℝ) := (1/h x - 1/g x)*M.atCut N k x*weight k
  have hp : t < t+1 := lt_add_one t
  refine Eq.trans ?_ ((integral_integral_swap (f := F)
    (M.joint_integrable N he hv)).trans ?_)
  · refine setIntegral_congr_fun measurableSet_Ioi (fun k hk => ?_)
    rw [← sub_mul,hj.eq_wave N.speed N.start hk (N.out hk) (N.inc hk) hp,
      hd.eq_wave M.speed M.start hk (M.out hk) (M.inc hk) hp,
      exact_difference M.speed N.speed (M.out hk) (M.inc hk) (N.out hk)
        (N.inc hk) M.start hk hp hp he hv, ← integral_mul_const]
    rfl
  · refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
    rw [mean, ← integral_const_mul]
    simp only [F,mul_assoc]

theorem mean_limit {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {u : ι → ℝ → ℝ} (W : ∀ i, Modes (u i) t) {E : ι → ℝ}
    (he : Tendsto E l (𝓝 0)) (hr : t < r)
    (hv : ∀ᶠ i in l, 0 ≤ E i ∧ ∀ x, t < x → |1/u i x - 1/g x| ≤ E i/x) :
    Tendsto (fun i => M.mean (W i) r) l (𝓝 (M.mean M r)) := by
  have ht := M.start
  unfold mean
  refine tendsto_integral_filter_of_dominated_convergence _
    (.of_forall fun i => M.weighted_measurable (W i) hr)
    (.of_forall fun i => ?_) ((weighted_integrable ht).div_const (Real.sqrt t)) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk using M.weighted_bound (W i) hk hr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hq : Tendsto (fun i => (W i).q k r) l (𝓝 (M.q k r)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hb := he.const_mul (k*r^2/t^2)
    rw [mul_zero] at hb
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hv] with i hi
    rw [norm_sub_rev]
    exact inner_stable ht hk hr (M.inc hk) ((W i).inc hk) hi.1 hi.2
  exact (kernel_limit ht hk (outer_lt (M.out hk) ht hr) (inner_lt (M.inc hk) ht hr)
    tendsto_const_nhds tendsto_const_nhds hq).mul_const (weight k)

end Modes

def frames (e : Exterior) (ht : 0 < t) := Modes.select (thermal_speed e ht) ht

/-- Planck-integrated response per unit optical density in horizon coordinates. -/
def pairing (e f : Exterior) (r : ℝ) :=
  let ht := horizonScale_pos e
  horizonScale e * (frames e ht).mean (frames f ht) (horizonScale e * r)

def envelope (e : Exterior) :=
  horizonScale e * thermalBudget (horizonScale e) / Real.sqrt (horizonScale e)

theorem envelope_nonneg (e : Exterior) : 0 ≤ envelope e :=
  div_nonneg (mul_nonneg (horizonScale_pos e).le (thermalBudget_nonneg (horizonScale_pos e)))
    (Real.sqrt_nonneg _)

theorem pairing_continuous (e f : Exterior) : ContinuousOn (pairing e f) (Ioi 1) := by
  have ht := horizonScale_pos e
  exact continuousOn_const.mul (((frames e ht).mean_continuous (frames f ht)).comp
    (continuousOn_const.mul continuousOn_id) (fun _ hx => lt_mul_of_one_lt_right ht hx))

theorem pairing_bound (e f : Exterior) (hr : 1 < r) :
    |pairing e f r| ≤ envelope e / Real.sqrt r := by
  have ht := horizonScale_pos e
  have hd := (frames e ht).mean_bound (frames f ht) (lt_mul_of_one_lt_right ht hr)
  rw [pairing,abs_mul,abs_of_pos ht,envelope]
  refine (mul_le_mul_of_nonneg_left hd ht.le).trans_eq ?_
  rw [Real.sqrt_mul ht.le,← div_mul_eq_div_div,mul_div_assoc]

theorem pairing_majorant (e f : Exterior) {z C : ℝ} (hr : 1 < r)
    (hc : 0 ≤ C) (hz : |z| ≤ C/r) :
    |z * pairing e f r| ≤ C*envelope e*decay r := by
  have hp := zero_lt_one.trans hr
  rw [abs_mul]
  exact (mul_le_mul hz (pairing_bound e f hr) (abs_nonneg _) (by positivity)).trans_eq
    (by unfold decay; ring)

theorem density_scaled (e f : Exterior) (ht : 0 < t) {C : ℝ}
    (hd : ∀ x, 1 < x → |1/f.g x - 1/e.g x| ≤ C/x) :
    ∀ x, t < x → |1/thermal f t x - 1/thermal e t x| ≤ C*t/x := by
  intro x hx
  exact (hd _ ((one_lt_div ht).mpr hx)).trans_eq (by rw [div_div_eq_mul_div])

theorem power_difference {e f : Exterior} (ht : f.τ = e.τ)
    {C : ℝ} (hc : 0 ≤ C) (hd : ∀ x, 1 < x → |1/f.g x - 1/e.g x| ≤ C/x) :
    sphericalPower f - sphericalPower e =
      ∫ x in Ioi 1, (1/f.g x - 1/e.g x)*pairing e f x := by
  let t := horizonScale e
  have h := horizonScale_pos e
  have hh : horizonScale f = t := by unfold t horizonScale; rw [ht]
  have hw := exteriorSpectrum_physical f
  rw [hh] at hw
  have he := (frames e h).power_identity (frames f h) (exteriorSpectrum_physical e)
    hw (exteriorSpectrum_integrable e) (exteriorSpectrum_integrable f)
    (mul_nonneg hc h.le) (density_scaled e f h hd)
  let F (x : ℝ) := (1/thermal f t x - 1/thermal e t x)*(frames e h).mean (frames f h) x
  have hs := integral_comp_mul_left_Ioi' F 1 h
  rw [smul_eq_mul, mul_one,← integral_const_mul] at hs
  refine he.trans (hs.symm.trans ?_)
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ => ?_)
  simp only [F,t,thermal,mul_div_cancel_left₀ _ h.ne',pairing]
  ring

theorem pairing_limit (e : Exterior) {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → Exterior} {E : ι → ℝ} (he : Tendsto E l (𝓝 0)) (hr : 1 < r)
    (hv : ∀ᶠ i in l, 0 ≤ E i ∧ ∀ x, 1 < x → |1/(f i).g x - 1/e.g x| ≤ E i/x) :
    Tendsto (fun i => pairing e (f i) r) l (𝓝 (pairing e e r)) := by
  have ht := horizonScale_pos e
  have hs := he.mul_const (horizonScale e)
  rw [zero_mul] at hs
  exact ((frames e ht).mean_limit (fun i => frames (f i) ht) hs
    (lt_mul_of_one_lt_right ht hr) (hv.mono (fun i h =>
      ⟨mul_nonneg h.1 ht.le,density_scaled e (f i) ht h.2⟩))).const_mul (horizonScale e)

end HawkingRadiation.Response
