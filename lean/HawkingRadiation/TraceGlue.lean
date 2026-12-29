import HawkingRadiation.HotFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Composition of adjacent radial intervals at a real frequency

The conserved Hermitian form relates the three terminal amplitudes.
Its symmetric norm inequality gives the triangle inequalities for
the square root of the logarithmic transmission loss.
-/

open Set Real
open scoped ComplexConjugate
noncomputable section

namespace HawkingRadiation.Uniform

/-- Two flows over the same optical density preserve the indefinite
Hermitian product wherever their intervals overlap. Evaluate at the
start and end of the shorter interval. -/
theorem LeadFlow.mixed_flux {B X C Y k : ℝ}
    (p : LeadFlow B X (k:ℂ)) (r : LeadFlow C Y (k:ℂ))
    (hB : B ≤ C) (hX : Y ≤ X) (hv : p.v = r.v) :
    p.a Y * conj (r.a Y) - p.b Y * conj (r.b Y) = p.a C := by
  let W (s : ℝ) := p.a s * conj (r.a s) - p.b s * conj (r.b s)
  have hc : Continuous (conj : ℂ → ℂ) := Complex.conjCLE.continuous
  have hs : Icc C Y ⊆ Icc B X := Icc_subset_Icc hB hX
  have hw : ContinuousOn W (Icc C Y) :=
    ((p.ca.mono hs).mul (hc.comp_continuousOn r.ca)).sub
      ((p.cb.mono hs).mul (hc.comp_continuousOn r.cb))
  have hd {f : ℝ → ℂ} {z : ℂ} {x : ℝ} (h : HasDerivAt f z x) :
      HasDerivAt (fun y => conj (f y)) (conj z) x :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt x h
  have hw' (s : ℝ) (hr : s ∈ Ioo C Y) : HasDerivAt W 0 s := by
    have hp : s ∈ Ioo B X := ⟨hB.trans_lt hr.1,hr.2.trans_le hX⟩
    refine (((p.da s hp).mul (hd (r.da s hr))).sub
      ((p.db s hp).mul (hd (r.db s hr)))).congr_deriv ?_
    simp only [map_div₀,map_add,map_mul,map_ofNat,Complex.conj_I,Complex.conj_ofReal,hv]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le r.order hw hw'
    intervalIntegrable_const
  have h : W Y = W C := by simpa [sub_eq_zero] using he.symm
  simpa only [W,r.a₀,r.b₀,map_one,map_zero,mul_one,mul_zero,sub_zero] using h

namespace FiniteLead

variable {t : ℝ}

/-- The real axis gives equality in the flux lower bound. -/
theorem real_flux (p : FiniteLead t) (k : ℝ) :
    ‖p.A k‖^2 - ‖(p.wave k).b p.X‖^2 = 1 := by
  have h := (p.wave (k:ℂ)).mixed_flux (p.wave k) le_rfl le_rfl rfl
  rw [(p.wave _).a₀,Complex.mul_conj,Complex.mul_conj,Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq,← Complex.ofReal_sub,← Complex.ofReal_one] at h
  exact Complex.ofReal_injective h

private theorem reflected_sq (p : FiniteLead t) (k : ℝ) :
    ‖(p.wave k).b p.X‖^2 = ‖p.A k‖^2-1 := by
  linarith only [p.real_flux k]

/-- Restricting a longer interval to its initial segment gives the same
terminal amplitude by the uniqueness used in the reflection identity. -/
private theorem initial_amplitude (p l : FiniteLead t) (ha : p.B = l.B)
    (hx : l.X ≤ p.X) (hl : p.g = l.g) (k : ℝ) :
    (p.wave k).a l.X = l.A k := by
  let f := p.wave (k:ℂ)
  have hs : Icc l.B l.X ⊆ Icc p.B p.X := Icc_subset_Icc ha.le hx
  have ho : Ioo l.B l.X ⊆ Ioo p.B p.X := Ioo_subset_Ioo ha.le hx
  let q : LeadFlow l.B l.X (k:ℂ) := {
    left := (l.wave k).left
    order := (l.wave k).order
    v := f.v
    hv := fun x h => f.hv x (ho h)
    a := f.a
    b := f.b
    ca := f.ca.mono hs
    cb := f.cb.mono hs
    a₀ := by rw [← ha,f.a₀]
    b₀ := by rw [← ha,f.b₀]
    da := fun x h => f.da x (ho h)
    db := fun x h => f.db x (ho h)
  }
  have he := q.reflection (by simp) (l.wave _) (by
    change (l.wave _).v = (p.wave _).v
    rw [l.optical,p.optical,hl])
  have hh := l.reflection (k := (k:ℂ)) (by simp)
  have h : conj (q.a l.X) = conj (l.A k) := he.symm.trans hh
  exact (starRingEnd ℂ).injective h

/-- Composition formula for a whole interval and two adjacent pieces. -/
theorem compose_real (p l r : FiniteLead t) (ha : p.B = l.B)
    (hb : l.X = r.B) (hc : r.X = p.X) (hl : p.g = l.g) (hr : p.g = r.g) (k : ℝ) :
    p.A k * conj (r.A k) - (p.wave k).b p.X * conj ((r.wave k).b r.X) = l.A k := by
  have hB : p.B ≤ r.B := by rw [ha,← hb]; exact (l.wave k).order
  have hx : l.X ≤ p.X := by rw [hb,← hc]; exact (r.wave k).order
  have he := (p.wave (k:ℂ)).mixed_flux (r.wave k) hB hc.le
    (by rw [p.optical,r.optical,hr])
  rw [congrArg (p.wave k).a hc,congrArg (p.wave k).b hc,
    ← congrArg (p.wave k).a hb,p.initial_amplitude l ha hx hl k] at he
  exact he

/-- The norm constraint from the composition formula is symmetric in
the three amplitudes, although the intervals have different roles. -/
theorem compose_bound (p l r : FiniteLead t) (ha : p.B = l.B)
    (hb : l.X = r.B) (hc : r.X = p.X) (hl : p.g = l.g) (hr : p.g = r.g) (k : ℝ) :
    ‖p.A k‖^2 + ‖l.A k‖^2 + ‖r.A k‖^2 - 1 ≤ 2*‖p.A k‖*‖l.A k‖*‖r.A k‖ := by
  have he : p.A k * conj (r.A k) - l.A k =
      (p.wave k).b p.X * conj ((r.wave k).b r.X) := by
    rw [← p.compose_real l r ha hb hc hl hr k,sub_sub_cancel]
  have h := abs_norm_sub_norm_le (p.A k * conj (r.A k)) (l.A k)
  rw [he,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_conj] at h
  have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow,p.reflected_sq k,r.reflected_sq k] at hh
  linarith only [hh]

private theorem ratio_le_loss (p : FiniteLead t) (k : ℝ) :
    ‖(p.wave k).b p.X‖ / ‖p.A k‖ ≤ √(-log (p.transmission k)) := by
  have ha := zero_lt_one.trans_le (p.bounded.lower (k:ℂ) (by simp))
  have hlog := log_le_sub_one_of_pos (p.range k).1
  apply Real.le_sqrt_of_sq_le
  rw [div_pow,p.reflected_sq k,sub_div,div_self (sq_pos_of_pos ha).ne']
  unfold transmission at hlog ⊢
  linarith only [hlog]

private theorem log_transmission (p : FiniteLead t) (k : ℝ) :
    -log (p.transmission k) = 2*log ‖p.A k‖ := by
  rw [transmission,one_div,log_inv,neg_neg,log_pow]
  norm_num

private theorem log_bound (p l r : FiniteLead t) (k : ℝ)
    (h : ‖p.A k‖^2 + ‖l.A k‖^2 + ‖r.A k‖^2 - 1 ≤ 2*‖p.A k‖*‖l.A k‖*‖r.A k‖) :
    √(-log (l.transmission k)) ≤ √(-log (p.transmission k)) + √(-log (r.transmission k)) := by
  have ha (q : FiniteLead t) : 0 < ‖q.A k‖ :=
    zero_lt_one.trans_le (q.bounded.lower (k:ℂ) (by simp))
  have hn (q : FiniteLead t) : 0 ≤ -log (q.transmission k) :=
    neg_nonneg.mpr (log_nonpos (q.range k).1.le (q.range k).2)
  have he : (‖l.A k‖ - ‖p.A k‖*‖r.A k‖)^2 ≤
      (‖(p.wave k).b p.X‖ * ‖(r.wave k).b r.X‖)^2 := by
    rw [mul_pow,p.reflected_sq k,r.reflected_sq k]
    linarith only [h]
  have hh := le_of_sq_le_sq he (by positivity)
  have hl : log (‖l.A k‖/(‖p.A k‖*‖r.A k‖)) ≤
      √(-log (p.transmission k))*√(-log (r.transmission k)) := by
    refine (log_le_sub_one_of_pos (div_pos (ha l) (mul_pos (ha p) (ha r)))).trans ?_
    refine le_trans ?_ (mul_le_mul (p.ratio_le_loss k) (r.ratio_le_loss k)
      (div_nonneg (norm_nonneg _) (ha r).le) (sqrt_nonneg _))
    rw [div_mul_div_comm,sub_le_iff_le_add,div_le_iff₀ (mul_pos (ha p) (ha r)),
      add_mul,one_mul,div_mul_cancel₀ _ (mul_pos (ha p) (ha r)).ne']
    exact sub_le_iff_le_add.mp hh
  rw [log_div (ha l).ne' (mul_pos (ha p) (ha r)).ne',log_mul (ha p).ne' (ha r).ne'] at hl
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [add_sq,sq_sqrt (hn p),sq_sqrt (hn r)]
  linarith only [hl,p.log_transmission k,l.log_transmission k,r.log_transmission k]

/-- At each real frequency the loss of either piece is controlled by
the losses of the whole segment and the complementary piece. -/
theorem log_triangle (p l r : FiniteLead t) (ha : p.B = l.B) (hb : l.X = r.B)
    (hc : r.X = p.X) (hl : p.g = l.g) (hr : p.g = r.g) (k : ℝ) :
    let D := fun f : FiniteLead t => √(-Real.log (f.transmission k))
    D l ≤ D p + D r ∧ D r ≤ D p + D l := by
  have h := p.compose_bound l r ha hb hc hl hr k
  exact ⟨p.log_bound l r k h,p.log_bound r l k (by linarith only [h])⟩

end FiniteLead
end HawkingRadiation.Uniform
