import HawkingRadiation.TraceLeadRatio

/-! # A corrected primitive for the imaginary-axis log amplitude

Differentiating the correction g(b/a)/R cancels the large frequency
term. The residual contains no derivatives of the reflection ratio.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform

namespace ImaginaryLead

variable {t σ r : ℝ} (p : ImaginaryLead t σ)

def corrected (r : ℝ) :=
  2*σ*log (p.a r) + (p.g r/r)*p.ratio r

def traceDensity (dg : ℝ → ℝ) (r : ℝ) :=
  p.g r/r^2 + ((dg r/r-p.g r/r^2) - p.g r/r^2*p.ratio r)*p.ratio r

theorem corrected_cont (ht : 0 < t) (hs : 0 < σ) (hc : ContinuousOn p.g (Icc p.B p.X)) :
    ContinuousOn p.corrected (Icc p.B p.X) := by
  have ha := p.ca.log (fun _ hr => p.amplitude_ne hs hr)
  have hg := hc.div continuousOn_id (fun _ hr => (p.radius_pos ht hr).ne')
  exact (continuousOn_const.mul ha).add (hg.mul (p.ratio_cont hs))

theorem density_cont (ht : 0 < t) (hs : 0 < σ) (hc : ContinuousOn p.g (Icc p.B p.X))
    {dg : ℝ → ℝ} (hd : ContinuousOn dg (Icc p.B p.X)) :
    ContinuousOn (p.traceDensity dg) (Icc p.B p.X) := by
  have hj := hd.div continuousOn_id (fun _ hr => (p.radius_pos ht hr).ne')
  have hg := hc.div (continuousOn_id.pow 2) (fun _ hr => pow_ne_zero 2 (p.radius_pos ht hr).ne')
  have hl := p.ratio_cont hs
  exact hg.add (((hj.sub hg).sub (hg.mul hl)).mul hl)

theorem corrected_deriv (ht : 0 < t) (hs : 0 < σ) (hr : r ∈ Ioo p.B p.X)
    {dg : ℝ → ℝ} (hd : HasDerivAt p.g (dg r) r) (hp : 0 < p.g r) :
    HasDerivAt p.corrected (p.traceDensity dg r) r := by
  have hx := Ioo_subset_Icc_self hr
  have ha := p.amplitude_ne hs hx
  have hR := p.radius_pos ht hx
  have he := ((p.da _ hr).log ha).const_mul (2*σ)
  have hg := hd.fun_div (hasDerivAt_id' r) hR.ne'
  refine (he.fun_add (hg.fun_mul (p.ratio_deriv ht hs hr))).congr_deriv ?_
  unfold traceDensity ratio
  field_simp
  ring

theorem corrected_integral (ht : 0 < t) (hs : 0 < σ) (hc : ContinuousOn p.g (Icc p.B p.X))
    {dg : ℝ → ℝ} (hd : ContinuousOn dg (Icc p.B p.X))
    (hg : ∀ x ∈ Ioo p.B p.X, HasDerivAt p.g (dg x) x)
    (hp : ∀ R ∈ Icc p.B p.X, 0 < p.g R) :
    2*σ*log (p.a p.X) = (∫ r in Ioc p.B p.X, p.traceDensity dg r) -
      (p.g p.X/p.X)*p.ratio p.X := by
  have hh := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le p.order
    (p.corrected_cont ht hs hc)
    (fun r hr => p.corrected_deriv ht hs hr (dg := dg) (hg _ hr) (hp _ (Ioo_subset_Icc_self hr)))
    ((p.density_cont ht hs hc hd).intervalIntegrable_of_Icc p.order)
  rw [intervalIntegral.integral_of_le p.order] at hh
  rw [hh,corrected,corrected,p.a₀,p.ratio_zero,log_one]
  ring

theorem density_bound (ht : 0 < t) (hs : 0 < σ) (hr : r ∈ Icc p.B p.X) (dg : ℝ → ℝ) :
    ‖p.traceDensity dg r‖ ≤ |p.g r/r^2| + (|dg r/r-p.g r/r^2| + |p.g r/r^2|) := by
  have hl : |p.ratio r| ≤ 1 := by
    rw [abs_of_nonneg (p.ratio_nonneg ht hs hr)]
    nlinarith only [p.ratio_sq_le hs hr,sq_nonneg (p.ratio r - 1)]
  rw [Real.norm_eq_abs,traceDensity]
  refine (abs_add_le ..).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) hl).trans ((abs_sub ..).trans ?_)
  rw [abs_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hl)

end ImaginaryLead
end HawkingRadiation.Uniform
