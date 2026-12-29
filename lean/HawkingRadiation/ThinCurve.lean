import HawkingRadiation.ThinCurveInverse

/-! # The limiting lapse and exterior mass from the exact charge integrals -/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff

namespace HawkingRadiation.Thin

open HawkingRadiation.Support

private theorem continuous_N :
    ContinuousOn (fun c => N (X c) c) (Icc (0:ℝ) (1/4)) := by
  have hh := X_smooth.continuousOn
  unfold N
  exact ((hh.const_mul _).sub continuousOn_const).add
    ((continuousOn_id.const_mul _).div hh (fun _ hc => (X_pos hc).ne'))

private theorem continuous_D :
    ContinuousOn (fun c => D (X c) c) (Icc (0:ℝ) (1/4)) := by
  have hh := X_smooth.continuousOn
  unfold D
  exact ((((hh.pow 2).const_mul _).sub
    ((continuousOn_const.add (continuousOn_id.const_mul _)).mul hh)).add
      (continuousOn_id.const_mul _)).sub
        (((continuousOn_id.pow 2).const_mul _).div hh (fun _ hc => (X_pos hc).ne'))

theorem lapse_integral :
    (∫ c in (0:ℝ)..1/4, 1/D (X c) c) = -log alpha := by
  have hi : (0:ℝ) ≤ 1/4 := by norm_num
  have hu : ContinuousOn (fun c => log (Y c)) (Icc (0:ℝ) (1/4)) :=
    fun _ hc => ((Y_regular hc).2.log (Y_pos hc).ne').continuousAt.continuousWithinAt
  have hd (c : ℝ) (hc : c ∈ Ioo (0:ℝ) (1/4)) :
      HasDerivAt (fun z => log (Y z)) (1/D (X c) c) c := by
    have hc' := Ioo_subset_Icc_self hc
    refine ((Y_regular hc').2.log (Y_pos hc').ne').congr_deriv ?_
    rw [D_eq hc']
    have hv := v_pos (Y_mem hc')
    have hy := Y_pos hc'
    field_simp
  have hf : ContinuousOn (fun c => 1/D (X c) c) (Icc (0:ℝ) (1/4)) :=
    continuousOn_const.div continuous_D (fun _ hc => (D_pos hc).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hi hu hd
    (hf.intervalIntegrable_of_Icc hi),Y_right,Y_left,log_one,zero_sub]

theorem lapse : exp (-(∫ c in (0:ℝ)..1/4, 1/D (X c) c)) = alpha := by
  rw [lapse_integral,neg_neg,exp_log alpha_pos]

theorem mass_integral :
    (∫ c in (0:ℝ)..1/4, N (X c) c/D (X c) c) = log (5/mass)-log (5/2) := by
  have hi : (0:ℝ) ≤ 1/4 := by norm_num
  have hu : ContinuousOn (fun c => -log (X c)) (Icc (0:ℝ) (1/4)) :=
    fun _ hc => (((dX_at hc).log (X_pos hc).ne').neg).continuousAt.continuousWithinAt
  have hd (c : ℝ) (hc : c ∈ Ioo (0:ℝ) (1/4)) :
      HasDerivAt (fun z => -log (X z)) (N (X c) c/D (X c) c) c := by
    have hc' := Ioo_subset_Icc_self hc
    refine (((dX_at hc').log (X_pos hc').ne').neg).congr_deriv ?_
    have hx := X_pos hc'
    have hv := D_pos hc'
    field_simp
  have hf := continuous_N.div continuous_D (fun _ hc => (D_pos hc).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hi hu hd
    (hf.intervalIntegrable_of_Icc hi),X_right,X_left]
  ring

theorem mass_eq :
    2*exp (-(∫ c in (0:ℝ)..1/4, N (X c) c/D (X c) c)) = mass := by
  have hm := mass_pos
  rw [mass_integral,neg_sub,exp_sub,exp_log (by norm_num : (0:ℝ) < 5/2),
    exp_log (by positivity : 0 < 5/mass)]
  field_simp

end HawkingRadiation.Thin
