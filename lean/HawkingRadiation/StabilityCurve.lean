import HawkingRadiation.TiltedSupport
import HawkingRadiation.LayerProfile
import HawkingRadiation.Optimum
import HawkingRadiation.SupportSmooth
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! # Quantitative regularity of the supporting curve

A two-sided perturbation of the support locates the lapse and the
effective charge. The needed uniform constants follow
from the compact parameter rectangle and the orientation of the layer.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Stability
open Support

variable {l m c d : ℝ}

theorem interior : lStar ∈ Ioo (59/100:ℝ) (63/100) := by
  constructor
  · refine lStar_mem.1.lt_of_ne ?_
    intro h
    have hu := slopeLHS_left moment_upper
    rw [h,lStar_eq] at hu
    exact lt_irrefl _ hu
  · refine lStar_mem.2.lt_of_ne ?_
    intro h
    have hu := slopeLHS_right moment_lower
    rw [← h,lStar_eq] at hu
    exact lt_irrefl _ hu

theorem G_lipschitz : ∃ B : ℝ, 0 ≤ B ∧
    ∀ l ∈ Icc (59/100:ℝ) (63/100), ∀ m ∈ Icc (59/100:ℝ) (63/100),
    ∀ c ∈ Icc (0:ℝ) (1/4), |G l c-G m c| ≤ B*|l-m| := by
  have hd : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => 1 / D (X p.1 p.2) p.2) params := by
    intro p hp
    have hx := contDiffOn_X p hp
    have hX : 0 < X p.1 p.2 := by linarith [(X_mem hp.1 hp.2).1]
    have hD := D_X_pos hp.1 hp.2
    have hh : ContDiffWithinAt ℝ ∞ (fun q => D (X q.1 q.2) q.2) params p := by
      unfold D
      fun_prop (disch := positivity)
    exact contDiffWithinAt_const.div hh hD.ne'
  obtain ⟨B,hB⟩ := hd.exists_lipschitzOnWith (by simp)
    ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨B,B.coe_nonneg,?_⟩
  intro l hl m hm c hc
  have hi := (continuous_G_integrand hl).intervalIntegrable 0 c (μ := volume)
  have hj := (continuous_G_integrand hm).intervalIntegrable 0 c (μ := volume)
  unfold G
  rw [← intervalIntegral.integral_sub hi hj,← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (B:ℝ)*|l-m|) ?_).trans ?_
  · intro x _
    have hu := hB.dist_le_mul (l,charge x) ⟨hl,charge_mem x⟩ (m,charge x) ⟨hm,charge_mem x⟩
    simpa [Prod.dist_eq,Real.dist_eq] using hu
  rw [sub_zero,abs_of_nonneg hc.1]
  exact mul_le_of_le_one_right (by positivity) (by linarith [hc.2])

/-- The parameter of a supporting inequality. This is data, not a uniqueness
assumption. Generic stability results quantify over the entire closed interval.
The low-priority instance specializes them to the luminosity minimum. -/
class Calibration where
  l : ℝ
  mem : l ∈ Icc (59/100:ℝ) (63/100)

instance (priority := low) optimalCalibration : Calibration := ⟨lStar,lStar_mem⟩

variable [Calibration]

def frameL : ℝ := Calibration.l
def frameA : ℝ := core frameL
def frameM : ℝ := mass frameL

theorem frameL_mem : frameL ∈ Icc (59/100:ℝ) (63/100) := Calibration.mem
theorem frameA_pos : 0 < frameA := core_pos _
theorem frameA_lt_one : frameA < 1 := (core_bounds frameL_mem).2
theorem frameM_pos : 0 < frameM := mass_pos _
theorem frameM_lt_two : frameM < 2 := (mass_upper frameL_mem).trans (by norm_num)

theorem G_increase (hc : c ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Icc (0:ℝ) (1/4))
    (h : c ≤ d) : (d-c)/20 ≤ G frameL d-G frameL c ∧ G frameL d-G frameL c ≤ d-c := by
  rcases h.eq_or_lt with rfl|h
  · simp
  have hi := Icc_subset_Icc hc.1 hd.2
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (G frameL)
    (fun x => 1 / D (X frameL x) x) h
    (fun _ hu => (hasDerivAt_G frameL_mem (hi hu)).continuousAt.continuousWithinAt)
    (fun _ hu => hasDerivAt_G frameL_mem (hi (Ioo_subset_Icc_self hu)))
  have hb := inv_D_bounds frameL_mem (hi (Ioo_subset_Icc_self hx))
  rw [hx'] at hb
  constructor
  · linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hb.1]
  · linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hb.2,h]

theorem K_increase (hc : c ∈ Icc (0:ℝ) (1/4)) (hd : d ∈ Icc (0:ℝ) (1/4))
    (h : c ≤ d) : 0 ≤ K frameL d-K frameL c ∧ K frameL d-K frameL c ≤ d-c := by
  rcases h.eq_or_lt with rfl|h
  · simp
  have hi := Icc_subset_Icc hc.1 hd.2
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope (K frameL) (kappa frameL) h
    (fun _ hu => (hasDerivAt_K frameL_mem (hi hu)).continuousAt.continuousWithinAt)
    (fun _ hu => hasDerivAt_K frameL_mem (hi (Ioo_subset_Icc_self hu)))
  have hb := kappa_bounds frameL_mem (hi (Ioo_subset_Icc_self hx))
  rw [hx'] at hb
  constructor
  · linarith only [(le_div_iff₀ (sub_pos.mpr h)).mp hb.1.le,h]
  · linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hb.2.le,h]

def radius (c : ℝ) := Layer.radius frameL 0 c

theorem radius_decrease : ∃ a : ℝ, 0 < a ∧ ∀ c ∈ Icc (0:ℝ) (1/4),
    ∀ d ∈ Icc (0:ℝ) (1/4), c ≤ d → a*(d-c) ≤ radius c-radius d := by
  let J := Icc (0:ℝ) (1/4)
  have hr : ContinuousOn radius J := fun _ hx =>
    (Layer.dradius frameL_mem 0 hx).continuousWithinAt
  have hv : ContinuousOn (Layer.rate frameL) J := by
    have hx := Layer.continuousOn_X_charge frameL_mem
    have hh : MapsTo (fun c : ℝ => (frameL,c)) J params := fun _ hc => ⟨frameL_mem,hc⟩
    have hn := continuousOn_N_X.comp (continuousOn_const.prodMk continuousOn_id) hh
    have hd := continuousOn_D_X.comp (continuousOn_const.prodMk continuousOn_id) hh
    exact ((Layer.continuousOn_Xc frameL_mem).div hx
      (fun _ hc => by linarith [(X_mem frameL_mem hc).1])).add
      (hn.div hd (fun _ hc => (D_X_pos frameL_mem hc).ne'))
  obtain ⟨z,hz,hmax⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1/4)).exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num)) (hr.mul hv)
  refine ⟨-(radius z*Layer.rate frameL z),neg_pos.mpr (mul_neg_of_pos_of_neg
    (Layer.radius_pos frameL_mem (by norm_num) hz) (Layer.rate_neg frameL_mem hz)),?_⟩
  intro c hc d hd h
  rcases h.eq_or_lt with rfl|h
  · simp
  have hi := Icc_subset_Icc hc.1 hd.2
  obtain ⟨x,hx,hx'⟩ := exists_hasDerivAt_eq_slope radius (fun x => radius x * Layer.rate frameL x)
    h (hr.mono hi) (fun x h' => (Layer.dradius frameL_mem 0 (hi (Ioo_subset_Icc_self h'))).hasDerivAt
      (mem_of_superset (Icc_mem_nhds h'.1 h'.2) hi))
  have hs : radius x * Layer.rate frameL x ≤ radius z * Layer.rate frameL z :=
    hmax (hi (Ioo_subset_Icc_self hx))
  rw [hx'] at hs
  linarith only [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

end HawkingRadiation.Stability
