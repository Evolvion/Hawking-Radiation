import HawkingRadiation.HotFlow
import HawkingRadiation.HeatBernsteinODE

/-! # The finite-lead Riccati equation on the positive imaginary axis

The increasing difference of squares keeps the denominator away from
zero. A comparison with a constant barrier then gives uniform decay of
the real reflection ratio as the imaginary frequency grows.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ImaginaryLead

variable {t σ r : ℝ} (p : ImaginaryLead t σ)

def ratio (r : ℝ) := p.b r / p.a r

theorem radius_pos (ht : 0 < t) (hr : r ∈ Icc p.B p.X) : 0 < r :=
  ht.trans_le (p.left.trans hr.1)

theorem energy_lower (hs : 0 < σ) (hr : r ∈ Icc p.B p.X) :
    1 ≤ p.a r^2 - p.b r^2 := by
  let E := fun x => p.a x^2 - p.b x^2
  have hd (x : ℝ) (hx : x ∈ Ioo p.B p.X) :
      HasDerivAt E (4*σ*p.b x^2/p.g x) x := by
    refine (((p.da x hx).fun_pow 2).fun_sub ((p.db x hx).fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn E (Icc p.B p.X) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ((p.ca.pow 2).sub (p.cb.pow 2)) ?_ ?_
    · rw [interior_Icc]
      exact fun _ hx => (hd _ hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    exact div_nonneg (by positivity) (p.speed x hx).1.le
  have h := hm (left_mem_Icc.mpr p.order) hr hr.1
  simpa [E,p.a₀,p.b₀] using h

theorem amplitude_ne (hs : 0 < σ) (hr : r ∈ Icc p.B p.X) : p.a r ≠ 0 := by
  intro h
  have hl := p.energy_lower hs hr
  rw [h] at hl
  nlinarith only [hl,sq_nonneg (p.b r)]

theorem ratio_cont (hs : 0 < σ) : ContinuousOn p.ratio (Icc p.B p.X) :=
  p.cb.div p.ca (fun _ hr => p.amplitude_ne hs hr)

theorem ratio_zero : p.ratio p.B = 0 := by rw [ratio,p.b₀,zero_div]

theorem ratio_sq_le (hs : 0 < σ) (hr : r ∈ Icc p.B p.X) : p.ratio r^2 ≤ 1 := by
  rw [ratio,div_pow,div_le_iff₀ (sq_pos_of_ne_zero (p.amplitude_ne hs hr))]
  linarith only [p.energy_lower hs hr]

theorem ratio_deriv (ht : 0 < t) (hs : 0 < σ) (hr : r ∈ Ioo p.B p.X) :
    HasDerivAt p.ratio ((1-p.ratio r^2)/r - 2*σ*p.ratio r/p.g r) r := by
  have hp := p.radius_pos ht (Ioo_subset_Icc_self hr)
  have hg := (p.speed r hr).1
  have hn := p.amplitude_ne hs (Ioo_subset_Icc_self hr)
  refine ((p.db _ hr).fun_div (p.da _ hr) hn).congr_deriv ?_
  unfold ratio
  field_simp
  ring

theorem ratio_nonneg (ht : 0 < t) (hs : 0 < σ) (hr : r ∈ Icc p.B p.X) :
    0 ≤ p.ratio r := by
  refine Heat.forward_nonneg hr.1 ((p.ratio_cont hs).mono (Icc_subset_Icc_right hr.2))
    p.ratio_zero.ge ?_
  intro x hx hn
  have hy := Ioo_subset_Ioo_right hr.2 hx
  have hz := Ioo_subset_Icc_self hy
  refine ⟨_,p.ratio_deriv ht hs hy,sub_nonneg.mpr ?_⟩
  exact (div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le) (p.speed x hy).1.le).trans
    (div_nonneg (sub_nonneg.mpr (p.ratio_sq_le hs hz)) (p.radius_pos ht hz).le)

theorem ratio_small (ht : 0 < t) (hs : 0 < σ) (hr : r ∈ Icc p.B p.X) :
    p.ratio r ≤ 1/(2*p.B*σ) := by
  have hb := ht.trans_le p.left
  let L := 1/(2*p.B*σ)
  have hl : 0 < L := by unfold L; positivity
  have hc : ContinuousOn (fun x => L-p.ratio x) (Icc p.B r) :=
    continuousOn_const.sub ((p.ratio_cont hs).mono (Icc_subset_Icc_right hr.2))
  refine sub_nonneg.mp (Heat.forward_nonneg (f := fun x => L-p.ratio x) hr.1 hc
    (by simpa only [p.ratio_zero,sub_zero] using hl.le) ?_)
  intro x hx hn
  have hy := Ioo_subset_Ioo_right hr.2 hx
  have hx' := hb.trans hx.1
  have hg := p.speed x hy
  have h₁ : p.g x ≤ 1 := hg.2.trans (sub_le_self _ (div_nonneg ht.le hx'.le))
  have h₂ : L ≤ p.ratio x := (sub_neg.mp hn).le
  refine ⟨_,(p.ratio_deriv ht hs hy).const_sub L,neg_nonneg.mpr (sub_nonpos.mpr ?_)⟩
  calc
    _ ≤ 1/x := div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hx'.le
    _ ≤ 1/p.B := one_div_le_one_div_of_le hb hx.1.le
    _ = 2*σ*L := by unfold L; field_simp
    _ ≤ 2*σ*p.ratio x := mul_le_mul_of_nonneg_left h₂ (by positivity)
    _ ≤ _ := le_div_iff₀ hg.1 |>.mpr
      (mul_le_of_le_one_right (mul_nonneg (by positivity) (hl.le.trans h₂)) h₁)

end HawkingRadiation.Uniform.ImaginaryLead
