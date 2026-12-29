import HawkingRadiation.WarmEnvelope
import HawkingRadiation.WarmBudget

/-!
# Gaussian comparison in horizon units

The comparison problem lives on the fixed radial coordinate r = R/t.
For a temperature interval one uses its lower endpoint in the transfer
and its upper endpoint in the Jensen threshold. The physically slower
segments and all their convergence assertions are constructed here.
-/
noncomputable section
namespace HawkingRadiation.Uniform
open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {x y t a b r : ℝ} {e : Exterior}

lemma profile_pos (hx : 0 < x) (hr : 1 < r) : 0 < profile x r := by
  have hr' := zero_lt_one.trans hr
  have hu := sub_pos.mpr ((div_lt_one hr').mpr hr)
  have hv : 0 < 1-(1-1/r) := by rw [sub_sub_cancel]; positivity
  refine lt_min hu ?_
  split
  · positivity
  · rename_i h
    rw [sub_pos,div_lt_one hr']
    linarith

lemma profile_continuous (x : ℝ) : ContinuousOn (profile x) (Ioi 1) := by
  have hr (r : ℝ) (hr : r ∈ Ioi (1:ℝ)) : r ≠ 0 := (zero_lt_one.trans hr).ne'
  let u := fun r : ℝ => 1-1/r
  have hu : ContinuousOn u (Ioi 1) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id hr)
  have hf : ContinuousOn (fun r => u r^2+x*u r*(1-u r)+x/8*(max (3*u r-1) 0)^2)
      (Ioi 1) := by fun_prop
  have hg : ContinuousOn (fun r : ℝ => 1-(7/4-49*x/32)/r) (Ioi 1) :=
    continuousOn_const.sub (continuousOn_const.div continuousOn_id hr)
  refine hu.inf (ContinuousOn.piecewise (t := Iic 4) ?_
    (hf.mono inter_subset_left) (hg.mono inter_subset_left))
  intro r h
  rw [frontier_Iic,mem_inter_iff,mem_singleton_iff] at h
  rw [h.2]
  norm_num [u]
  ring

def density (x r : ℝ) := (x/(4*π))/profile x r

lemma density_continuous (hx : 0 < x) : ContinuousOn (density x) (Ioi 1) :=
  continuousOn_const.div (profile_continuous x) (fun _ hr => (profile_pos hx hr).ne')

lemma density_monotone (hx : 0 < x) (hxy : x ≤ y) (hr : 1 < r) :
    density x r ≤ density y r := by
  rw [density,density,div_le_div_iff₀ (profile_pos hx hr) (profile_pos (hx.trans_le hxy) hr),
    div_mul_eq_mul_div,div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hr' := zero_lt_one.trans hr
  have hu := sub_pos.mpr ((div_lt_one hr').mpr hr)
  simp only [profile]
  rw [mul_min_of_nonneg _ _ hx.le,mul_min_of_nonneg _ _ (hx.le.trans hxy)]
  refine min_le_min (mul_le_mul_of_nonneg_right hxy hu.le) ?_
  split
  · linarith only [mul_le_mul_of_nonneg_right hxy (sq_nonneg (1-1/r))]
  · have hh : 0 ≤ 1-7/4/r := by rw [sub_nonneg,div_le_one hr']; linarith
    have hu := mul_le_mul_of_nonneg_right hxy hh
    field_simp at hu ⊢
    linarith

lemma density_le (hx : 0 < x) (hl : x ≤ e.τ) (hr : 1 < r) :
    density x r ≤ horizonScale e * (1/thermal e (horizonScale e) (horizonScale e*r)) := by
  have ht := horizonScale_pos e
  rw [thermal,mul_div_cancel_left₀ _ ht.ne',← mul_div_assoc,mul_one]
  exact (density_monotone hx hl hr).trans
    (div_le_div_of_nonneg_left ht.le (e.speed_bounds hr).1 (speed_profile e hr))

private lemma scale_Icc (ht : 0 < t) (hr : r ∈ Icc a b) : t*r ∈ Icc (t*a) (t*b) :=
  ⟨mul_le_mul_of_nonneg_left hr.1 ht.le,mul_le_mul_of_nonneg_left hr.2 ht.le⟩

private lemma scale_Ioo (ht : 0 < t) (hr : r ∈ Ioo a b) : t*r ∈ Ioo (t*a) (t*b) :=
  ⟨mul_lt_mul_of_pos_left hr.1 ht,mul_lt_mul_of_pos_left hr.2 ht⟩

def LeadFlow.rebase {k : ℂ} (ht : 0 < t) (p : LeadFlow (t*a) (t*b) k) : LeadFlow a b k where
  left := pos_of_mul_pos_right p.left ht.le
  order := le_of_mul_le_mul_left p.order ht
  v r := t*p.v (t*r)
  hv _ hr := mul_nonneg ht.le (p.hv _ (scale_Ioo ht hr))
  a r := p.a (t*r)
  b r := p.b (t*r)
  ca := p.ca.comp (continuousOn_const.mul continuousOn_id) (fun _ => scale_Icc ht)
  cb := p.cb.comp (continuousOn_const.mul continuousOn_id) (fun _ => scale_Icc ht)
  a₀ := p.a₀
  b₀ := p.b₀
  da r hr := by
    refine ((p.da _ (scale_Ioo ht hr)).scomp r ((hasDerivAt_id' r).const_mul t)).congr_deriv ?_
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    have hr' := Complex.ofReal_ne_zero.mpr
      ((pos_of_mul_pos_right p.left ht.le).trans hr.1).ne'
    rw [Complex.real_smul,Complex.ofReal_mul]
    push_cast
    field_simp
  db r hr := by
    refine ((p.db _ (scale_Ioo ht hr)).scomp r ((hasDerivAt_id' r).const_mul t)).congr_deriv ?_
    have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
    have hr' := Complex.ofReal_ne_zero.mpr
      ((pos_of_mul_pos_right p.left ht.le).trans hr.1).ne'
    rw [Complex.real_smul,Complex.ofReal_mul]
    push_cast
    field_simp

def Segment.rebase (ht : 0 < t) (p : Segment (t*a) (t*b)) : Segment a b where
  v r := t*p.v (t*r)
  wave k := (p.wave k).rebase ht
  optical k := by simp [LeadFlow.rebase,p.optical]
  finite := by
    obtain ⟨V,hV,hv⟩ := p.finite
    exact ⟨t*V,mul_nonneg ht.le hV,fun _ hr =>
      mul_le_mul_of_nonneg_left (hv _ (scale_Ioo ht hr)) ht.le⟩

theorem profile_segment (hx : 0 < x) (ha : 1 < a) (hab : a ≤ b) :
    ∃ p : Segment a b, p.v = density x := by
  have hc := (density_continuous hx).mono
    (show Icc a b ⊆ Ioi 1 from fun _ hr => ha.trans_le hr.1)
  have hv (r : ℝ) (hr : r ∈ Ioo a b) : 0 ≤ density x r :=
    div_nonneg (by positivity) (profile_pos hx (ha.trans hr.1)).le
  choose wave hw using finite_wave (zero_lt_one.trans ha) hab (density x) hc hv
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨⟨density x,wave,hw,⟨V,(norm_nonneg _).trans (hV _ (left_mem_Icc.mpr hab)),
    ?_⟩⟩,rfl⟩
  intro r hr
  exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hV r (Ioo_subset_Icc_self hr))


lemma threshold_anti {s : ℝ} (hs : 0 < s) (hx : 0 < x) (hxy : x ≤ y) :
    threshold s y ≤ threshold s x := by
  have hw := W_pos hs
  have hy := hx.trans_le hxy
  have he := log_le_log (by positivity : 0 < W s/(4*y^2*(π^4/15)))
    (show W s/(4*y^2*(π^4/15)) ≤ W s/(4*x^2*(π^4/15)) by gcongr)
  unfold threshold
  linarith only [mul_le_mul_of_nonneg_left he hw.le]

abbrev physicalProbability (e : Exterior) :=
  unscale (horizonScale e) (exteriorSpectrum e)

lemma gaussian_physical_integrable (e : Exterior) (s : ℝ) :
    IntegrableOn (fun k => gauss s k * log (physicalProbability e k)) (Ioi 0) := by
  have hm := exteriorSpectrum_measurable e
  refine (exterior_log_budget e).1.mono'
    (Measurable.aestronglyMeasurable (by unfold gauss physicalProbability unscale; fun_prop)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hh := (exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk
  have hn := log_nonpos hh.1.le hh.2
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ gauss s k from (exp_pos _).le),
    Real.norm_eq_abs,abs_of_nonpos hn]
  exact mul_le_of_le_one_left (neg_nonneg.mpr hn)
    (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

private lemma gaussian_fatou {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    {A : ℕ → ℂ → ℂ} (ha : ∀ n, BoundedAmplitude (A n))
    (hl : ∀ k > 0, Tendsto (fun n => probability (A n) k) atTop (𝓝 (physicalProbability e k)))
    (hb : ∃ᶠ n in atTop, cost s (probability (A n)) ≤ C) :
    cost s (physicalProbability e) ≤ C := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (n : ℕ) (k : ℝ) := gauss s k * log (probability (A n) k)
  let f (k : ℝ) := gauss s k * log (physicalProbability e k)
  have hi (n : ℕ) : Integrable (F n) μ := (ha n).log_integrable hs
  have hlim : ∀ᵐ k ∂μ, Tendsto (fun n => F n k) atTop (𝓝 (f k)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hh := (exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk
    exact ((hl k hk).log hh.1.ne').const_mul _
  have hfat : liminf (fun n => ∫⁻ k, ‖F n k‖ₑ ∂μ) atTop ≤ ENNReal.ofReal C := by
    apply liminf_le_of_frequently_le'
    refine hb.mono ?_
    intro n hn
    have he (k : ℝ) : ‖F n k‖ = -F n k := by
      have hh := (ha n).probability_range k
      exact abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (log_nonpos hh.1.le hh.2))
    rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
    simp_rw [he,integral_neg]
    exact ENNReal.ofReal_le_ofReal hn
  have hnorm := (lintegral_enorm_le_liminf_of_tendsto hlim
    (fun n => (hi n).1.aemeasurable.enorm)).trans hfat
  have hf := gaussian_physical_integrable e s
  refine (neg_le_abs _).trans ?_
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_enorm hf.1]
  exact ENNReal.toReal_le_of_le_ofReal hC hnorm

/-- Gaussian ordering with the physical exterior on one side. The
comparison may use any family of finite horizon-unit segments that is
at least as fast as the envelope at the lower temperature. A subsequence
of cost bounds suffices. -/
theorem gaussian_physical_order {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hx : 0 < x) (hl : x ≤ e.τ) {l r : ℕ → ℝ}
    (ha : ∀ n, 1 < l n) (ha' : Tendsto l atTop (𝓝 1)) (hb : Tendsto r atTop atTop)
    (p : ∀ n, Segment (l n) (r n))
    (hv : ∀ n R, R ∈ Ioo (l n) (r n) → (p n).v R ≤ density x R)
    (hc : ∃ᶠ n in atTop, cost s (probability (p n).A) ≤ C) :
    cost s (physicalProbability e) ≤ C := by
  let t := horizonScale e
  have ht := horizonScale_pos e
  have ha₁ (n : ℕ) := lt_mul_of_one_lt_right ht (ha n)
  have hab (n : ℕ) := mul_le_mul_of_nonneg_left (p n).order ht.le
  have ha₂ := ha'.const_mul t
  rw [mul_one] at ha₂
  obtain ⟨q,hq,hl'⟩ := exterior_segments (a := fun n => t*l n) (b := fun n => t*r n)
    e ha₁ hab ha₂ (hb.const_mul_atTop ht)
  let Q (n : ℕ) := (q n).rebase ht
  have hu (n : ℕ) : ContinuousOn (Q n).v (Icc (l n) (r n)) := by
    have hg := thermal_speed e ht
    have hh : ContinuousOn (q n).v (Icc (t*l n) (t*r n)) := by
      rw [hq]
      exact fun _ hr => (continuousAt_const.div
        (hg.diff ((ha₁ n).trans_le hr.1)).continuousAt
        (hg.pos ((ha₁ n).trans_le hr.1)).ne').continuousWithinAt
    exact continuousOn_const.mul (hh.comp (continuousOn_const.mul continuousOn_id)
      (fun _ => scale_Icc ht))
  refine gaussian_fatou (A := fun n => (Q n).A) hs hC (fun n => (Q n).bounded) hl' ?_
  apply hc.mono
  intro n hn
  refine ((p n).gaussian_order (Q n) (hu n) ?_ hs).trans hn
  intro R hR
  simp only [Q,Segment.rebase,hq]
  exact (hv n R hR).trans (density_le hx hl ((ha n).trans hR.1))


lemma gaussian_exterior (e : Exterior) {s : ℝ} (hs : 0 < s) :
    W s + threshold s (horizonScale e) - cost s (physicalProbability e) ≤
      W s * luminosity (exteriorSpectrum e) := by
  have ht := horizonScale_pos e
  have ht' := gaussian_tangent hs ht zero_lt_one
    (G := physicalProbability e) (D := exteriorSpectrum e)
    (fun k hk => ((exteriorSpectrum_physical e).transmission_bounds ht k hk).1)
    (fun _ hk => (mul_div_cancel_left₀ _ (by positivity)).le)
    (gaussian_physical_integrable e s) (exteriorSpectrum_integrable e)
  rwa [log_one,sub_zero,mul_one,one_mul] at ht'

/-- The outstanding numerical input may be stated entirely in terms of
the comparison profile, with no actual waves in the input. -/
theorem gaussian_interval {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hx : 0 < x) (hτ : e.τ ∈ Icc x y) {l r : ℕ → ℝ}
    (ha : ∀ n, 1 < l n) (ha' : Tendsto l atTop (𝓝 1)) (hb : Tendsto r atTop atTop)
    (p : ∀ n, Segment (l n) (r n))
    (hv : ∀ n R, R ∈ Ioo (l n) (r n) → (p n).v R ≤ density x R)
    (hc : ∃ᶠ n in atTop, cost s (probability (p n).A) ≤ C)
    (hgap : W s*y/8 < threshold s (y/(4*π)) - C) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  have ht := gaussian_physical_order hs hC hx hτ.1 ha ha' hb p hv hc
  have hu := threshold_anti hs (horizonScale_pos e)
    (div_le_div_of_nonneg_right hτ.2 (by positivity : 0 ≤ 4*π))
  apply lt_of_mul_lt_mul_left _ (W_pos hs).le
  linarith only [mul_le_mul_of_nonneg_left hτ.2 (W_pos hs).le,
    hgap,ht,hu,gaussian_exterior e hs]

def comparisonSegment {x : ℝ} (hx : 0 < x) (n : ℕ) :
    Segment (1+1/(n+1:ℝ)) (1+(n+1:ℝ)) :=
  (profile_segment hx (lt_add_of_pos_right _ (by positivity))
    (add_le_add_right ((div_le_one (by positivity : 0 < (n+1:ℝ))).mpr
      (by simp) |>.trans (by simp)) 1)).choose

def comparisonCost {x : ℝ} (hx : 0 < x) (s : ℝ) (n : ℕ) :=
  cost s (probability (comparisonSegment hx n).A)

theorem gaussian_profile {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hx : 0 < x) (hτ : e.τ ∈ Icc x y)
    (hc : ∃ᶠ n in atTop, comparisonCost hx s n ≤ C)
    (hgap : W s*y/8 < threshold s (y/(4*π)) - C) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  refine gaussian_interval hs hC hx hτ (fun n => lt_add_of_pos_right _ (by positivity))
    ?_ ?_ (comparisonSegment hx) ?_ hc hgap
  · simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
  · exact tendsto_atTop_add_const_left _ 1
      (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  intro n R hR
  have hv : (comparisonSegment hx n).v = density x := by
    unfold comparisonSegment
    exact (profile_segment hx (lt_add_of_pos_right _ (by positivity))
      (le_trans hR.1.le hR.2.le)).choose_spec
  rw [hv]

end HawkingRadiation.Uniform
