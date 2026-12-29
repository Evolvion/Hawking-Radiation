import HawkingRadiation.ReferenceWave
import HawkingRadiation.ReferenceWaveLog
import HawkingRadiation.Expansion

/-! # Limiting harmonic shift without inverting the limiting radius

The smooth radial inverse degenerates on the two constant leads.
Evaluate the middle integral in the layer parameter and the other
pieces in the physical radius. This proves convergence directly.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open HawkingRadiation.Uniform

namespace Offset
open Layer Support

variable {l d : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100))

def left (l d x : ℝ) := 1/(A l d 0*(max x 2-1)*(max x 2-1+charge d))

def middle (l d u : ℝ) :=
  (Xc l (q d u)*dq d u + width d + aux l d u*T l d u) /
  (A l d u*B l (charge d) u*(aux l d u^2-aux l d u+q d u))

def total (l d : ℝ) :=
  (∫ x in (2:ℝ)..Layer.rad l d 0, left l d x) +
  (∫ u in (0:ℝ)..1, middle l d u) - log (1-1/X l 0)/B l d 1

include hl

theorem left_cont : Continuous (Function.uncurry (left l)) := by
  have ha := continuous_A hl 0
  have hc := continuous_charge
  have hx (p : ℝ × ℝ) : 0 < max p.2 2-1 := by linarith [le_max_right p.2 (2:ℝ)]
  have he (p : ℝ × ℝ) : 0 < max p.2 2-1+charge p.1 :=
    add_pos_of_pos_of_nonneg (hx p) (charge_mem p.1).1
  unfold Function.uncurry left
  exact continuous_const.div (by fun_prop)
    (fun p => (mul_pos (mul_pos (exp_pos _) (hx p)) (he p)).ne')

theorem joint :
    Continuous (Function.uncurry (A l)) ∧ Continuous (Function.uncurry (B l)) := by
  have hh : Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.1,p.2)) := by fun_prop
  have hw : Continuous (Function.uncurry (fun p : ℝ × ℝ => W l p.1)) :=
    by simpa only [Function.uncurry,Function.comp_def] using! (continuous_W hl).comp hh
  have ht : Continuous (Function.uncurry (fun p : ℝ × ℝ => T l p.1)) :=
    by simpa only [Function.uncurry,Function.comp_def] using! (continuous_T hl).comp hh
  exact ⟨Real.continuous_exp.comp
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (a₀ := 1) (μ := volume) hw continuous_snd),
    (continuous_const.sub continuous_fst).mul (Real.continuous_exp.comp
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (a₀ := 0) (μ := volume) ht continuous_snd))⟩

theorem middle_cont : Continuous (Function.uncurry (middle l)) := by
  have hq : Continuous (fun p : ℝ × ℝ => q p.1 p.2) := continuous_q
  have hd : Continuous (fun p : ℝ × ℝ => dq p.1 p.2) := continuous_dq
  have hx : Continuous (fun p : ℝ × ℝ => Xc l (q p.1 p.2)) :=
    (continuousOn_Xc hl).comp_continuous hq (fun _ => q_mem _ _)
  have hu : Continuous (fun p : ℝ × ℝ => aux l p.1 p.2) := continuous_aux hl
  have ht : Continuous (fun p : ℝ × ℝ => T l p.1 p.2) := continuous_T hl
  have hc := continuous_charge
  have ha : Continuous (fun p : ℝ × ℝ => A l p.1 p.2) := (joint hl).1
  have hb : Continuous (fun p : ℝ × ℝ => B l (charge p.1) p.2) :=
    (joint hl).2.comp ((hc.comp continuous_fst).prodMk continuous_snd)
  have hp (p : ℝ × ℝ) : 0 < aux l p.1 p.2^2-aux l p.1 p.2+q p.1 p.2 := by
    nlinarith [aux_gt hl p.1 p.2,(q_mem p.1 p.2).1]
  unfold Function.uncurry middle width
  refine Continuous.div ?_ ?_ ?_
  · exact ((hx.mul hd).add ((hc.comp continuous_fst).pow 2)).add (hu.mul ht)
  · exact (ha.mul hb).mul (((hu.pow 2).sub hu).add hq)
  · intro p
    have hb' := B_pos l p.2 (by linarith [(charge_mem p.1).2] : charge p.1 < 2)
    exact (mul_pos (mul_pos (exp_pos _) hb') (hp p)).ne'

theorem total_cont : ContinuousAt (total l) 0 := by
  have hr : Continuous (fun d => Layer.rad l d 0) := by
    have hu : Continuous (fun d => aux l d 0) :=
      (continuous_aux hl).comp (continuous_id.prodMk continuous_const)
    simp_rw [aux_eq_shape l _ (le_refl 0)] at hu
    exact hu.mul (continuous_B hl 0)
  have hh : Continuous (fun d => ∫ x in (2:ℝ)..Layer.rad l d 0, left l d x) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (left_cont hl) hr
  have hi : Continuous (fun d => ∫ u in (0:ℝ)..1, middle l d u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (middle_cont hl) 0 1
  exact (hh.add hi).continuousAt.sub (continuousAt_const.div
    (continuous_B hl 1).continuousAt (B_pos l 1 (by norm_num : (0:ℝ) < 2)).ne')

theorem middle_eq (hd : d ∈ Ioc (0:ℝ) (1/4)) :
    (∫ r in Layer.rad l d 0..Layer.rad l d 1, travel (exterior hl hd).g r) =
    ∫ u in (0:ℝ)..1, middle l d u := by
  have hv : ContinuousOn (travel (exterior hl hd).g) (Layer.rad l d '' uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    rintro _ ⟨u,hu,rfl⟩
    have hr : 1 < Layer.rad l d u := (by linarith [left_boundary hl hd] :
      1 < Layer.rad l d 0).trans_le ((rad_strictMono hl hd).monotone hu.1)
    have hg := ((exterior hl hd).speed_bounds hr).1
    have hx := zero_lt_one.trans hr
    exact (continuousAt_const.div (((exterior hl hd).dg hr).continuousAt.mul
      (continuousAt_id.pow 2)) (by dsimp; positivity)).continuousWithinAt
  rw [← intervalIntegral.integral_comp_mul_deriv' (fun u _ => Layer.drad hl d u)
    (velocity_smooth hl d).continuous.continuousOn hv]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le zero_le_one]
  intro u hu
  have hb := B_pos l u (by linarith [hd.2] : d < 2)
  have hs : 0 < shape l d u := by
    rw [← aux_eq_shape l d hu.1]
    linarith [aux_gt hl d u]
  have ha : 0 < A l d u := exp_pos _
  have hf : 0 < shape l d u^2-shape l d u+q d u := by
    rw [← aux_eq_shape l d hu.1]
    nlinarith [aux_gt hl d u,(q_mem d u).1]
  change 1/((Ar l d (Layer.rad l d u)*Fr l d (Layer.rad l d u))*(Layer.rad l d u)^2) *
    velocity l d u = middle l d u
  simp only [Ar,Fr,Br,qr,metricF,pressureQ,Function.comp_apply,back_rad hl hd,id_eq,
    middle,charge_eq (Ioc_subset_Icc_self hd),aux_eq_shape l d hu.1,velocity,stationary_tangent]
  unfold Layer.rad
  field_simp

end Offset
end HawkingRadiation.ReferenceWave
