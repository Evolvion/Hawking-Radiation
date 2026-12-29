import HawkingRadiation.NearHorizonPower
import HawkingRadiation.TransitionCross

/-! # Compact frequency windows for finite spherical comparisons -/

open Filter Set Real MeasureTheory
noncomputable section
namespace HawkingRadiation
open HawkingRadiation.Uniform Response

structure ThermalWindow where
  low : ℝ
  high : ℝ
  temp : ℝ
  pos : 0 < low
  lt : low < high
  warm : 0 < temp

namespace ThermalWindow

variable (b : ThermalWindow) {D : ℝ → ℝ} {k : ℝ}

def middle (D : ℝ → ℝ) :=
  ∫ k in Icc b.low b.high, D k * weight k

def tails (D : ℝ → ℝ) :=
  (∫ k in Ioc 0 b.low, D k * weight k) + ∫ k in Ioi b.high, D k * weight k

def limit :=
  60/(π^2*b.temp^2) * (b.low + (b.high+1)/(exp b.high - 1))

theorem split (hD : FinitePower D) : luminosity D = b.middle D + b.tails D := by
  unfold FinitePower at hD
  have hc := hD.mono_set (Ioi_subset_Ioi b.pos.le)
  have ht := hc.mono_set (Ioi_subset_Ioi b.lt.le)
  rw [luminosity_integral, ← intervalIntegral.integral_interval_add_Ioi hD hc,
    ← intervalIntegral.integral_interval_add_Ioi hc ht,
    intervalIntegral.integral_of_le b.pos.le, intervalIntegral.integral_of_le b.lt.le,
    middle, tails, integral_Icc_eq_integral_Ioc, add_left_comm]

private theorem weighted_flux (hk : 0 < k)
    (h : D k ≤ 1/(4*k^2*(b.temp/(4*π))^2)) :
    D k * weight k ≤ 60/(π^2*b.temp^2) * f₀ k := by
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  have ht := b.warm
  refine (mul_le_mul_of_nonneg_right h (weight_pos hk).le).trans_eq ?_
  unfold weight Spectrum.p f₀
  field_simp
  ring

private theorem low_major (hk : 0 < k) (h : D k ≤ 1/(4*k^2*(b.temp/(4*π))^2)) :
    D k * weight k ≤ 60/(π^2*b.temp^2) := by
  refine (b.weighted_flux hk h).trans (mul_le_of_le_one_right (by positivity) ?_)
  rw [f₀, div_le_iff₀ (sub_pos.mpr (one_lt_exp_iff.mpr hk))]
  linarith only [add_one_le_exp k]

private theorem high_major (hk : b.high < k)
    (h : D k ≤ 1/(4*k^2*(b.temp/(4*π))^2)) :
    D k * weight k ≤ 60/(π^2*b.temp^2) * (exp b.high/(exp b.high - 1)) * boltzmann k := by
  have hh := b.pos.trans b.lt
  have hk₀ := hh.trans hk
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hk₀)
  have ht := sub_pos.mpr (one_lt_exp_iff.mpr hh)
  rw [mul_assoc]
  refine (b.weighted_flux hk₀ h).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [f₀, boltzmann, exp_neg]
  field_simp
  linarith only [exp_le_exp.mpr hk.le]

theorem flux_bound (hD : FinitePower D)
    (hflux : ∀ {k : ℝ}, 0 < k → D k ∈ Ioc (0:ℝ) (1/(4*k^2*(b.temp/(4*π))^2))) :
    b.tails D ∈ Icc (0:ℝ) b.limit := by
  unfold FinitePower at hD
  have ht := (b.pos.trans b.lt).le
  have hl : (∫ k in Ioc 0 b.low, D k * weight k) ≤ 60/(π^2*b.temp^2) * b.low := by
    refine (setIntegral_mono_on (hD.mono_set Ioc_subset_Ioi_self)
      (g := fun _ => 60/(π^2*b.temp^2))
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ioc (fun _ hk => b.low_major hk.1 (hflux hk.1).2)).trans_eq ?_
    rw [setIntegral_const, volume_real_Ioc, sub_zero, max_eq_left b.pos.le,
      smul_eq_mul, mul_comm]
  have hh : (∫ k in Ioi b.high, D k * weight k) ≤
      60/(π^2*b.temp^2) * ((b.high+1)/(exp b.high - 1)) := by
    refine (setIntegral_mono_on (hD.mono_set (Ioi_subset_Ioi ht))
      ((boltzmann_integrable ht).const_mul _) measurableSet_Ioi
      (fun _ hk => b.high_major hk (hflux (ht.trans_lt hk)).2)).trans_eq ?_
    rw [integral_const_mul, boltzmann_tail ht, exp_neg]
    have hp := exp_pos b.high
    field_simp
  have hn {k : ℝ} (hk : 0 < k) := mul_nonneg (hflux hk).1.le (weight_pos hk).le
  unfold tails
  rw [limit, mul_add]
  exact ⟨add_nonneg (setIntegral_nonneg measurableSet_Ioc (fun _ hk => hn hk.1))
    (setIntegral_nonneg measurableSet_Ioi (fun _ hk => hn (ht.trans_lt hk))), add_le_add hl hh⟩

theorem physical_bound {e : Exterior} (ht : b.temp ≤ e.τ) :
    b.tails (exteriorSpectrum e) ∈ Icc (0:ℝ) b.limit := by
  refine b.flux_bound (exteriorSpectrum_integrable e) ?_
  intro k hk
  have hp := horizonScale_pos e
  have hc := b.warm
  have hh : b.temp/(4*π) ≤ horizonScale e :=
    div_le_div_of_nonneg_right ht (by positivity)
  obtain ⟨P,Q,ho,hi,r,hr,he⟩ := exteriorSpectrum_physical e k hk
  rw [he,← value_eq hp hk]
  exact Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity) (by gcongr))
    (value_bounds ho hi hp hk hr)

def difference (e : Exterior) :=
  b.middle (exteriorSpectrum e) - b.middle (Charged.spectrum e.τ)

theorem error {e : Exterior} (ht : b.temp ≤ e.τ) :
    |sphericalPower e - Charged.power e.τ - b.difference e| ≤ b.limit := by
  obtain ⟨hl,hu⟩ := b.physical_bound ht
  have hx : b.temp ≤ (Charged.exterior e.τ).τ := by rw [Charged.temperature e.temperature]; exact ht
  obtain ⟨cl,cu⟩ := b.physical_bound hx
  rw [sphericalPower,Charged.power,difference,Charged.spectrum,
    b.split (exteriorSpectrum_integrable _),b.split (exteriorSpectrum_integrable _)]
  exact abs_le.mpr ⟨by linarith only [cl,cu,hl,hu],by linarith only [cl,cu,hl,hu]⟩

end ThermalWindow
end HawkingRadiation
