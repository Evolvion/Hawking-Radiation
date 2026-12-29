import HawkingRadiation.ColdWallCompare

/-! # Control of the phase by a companion solution -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall.Slab
open Transfer Weyl

open ColdBox
variable {g : ℝ → ℝ} {a l A h₁ h r R K k t u v z p : ℝ}

variable {w : Wave g k (Ioi t)} {y Z : Wave (fun _ => h) K (Ioi 0)}

def rate (y : Wave (fun _ => h) K (Ioi 0)) (x : ℝ) :=
  1/(h*x^2*y.u x^2)

theorem dratio (hK : 0 < K) (hh : 0 < h) (hr : 0 < r)
    (hy : 0 < y.u r) (hz : y.wronskian Z r = 1/K) :
    HasDerivAt (fun x => Z.u x/y.u x) (rate y r) r := by
  refine ((Z.du hr).fun_div (y.du hr) hy.ne').congr_deriv ?_
  unfold Wave.wronskian at hz
  unfold rate
  field_simp at hz ⊢
  linarith

theorem primitive (hg : Speed g t) (hK : 0 < K) (hh : 0 < h)
    (hr : t < r) (hrR : r ≤ R) (hf : ∀ x ∈ Icc r R, h ≤ g x)
    (ha : ∀ x ∈ Icc r R, ahead w x (y.u x) (y.v x)) (hy : ∀ x ∈ Icc r R, 0 < y.u x)
    (hz : y.wronskian Z r = 1/K) :
    (∫ x in r..R, kernel w x) ≤ Z.u R/y.u R - Z.u r/y.u r := by
  have hp := hg.radius_pos hr
  have hd (x : ℝ) (hx : x ∈ Icc r R) :
      HasDerivAt (fun s => Z.u s/y.u s) (rate y x) x := by
    refine dratio hK hh (hp.trans_le hx.1) (hy x hx) ?_
    exact (y.wronskian_eq Z (convex_Ioi 0) Subset.rfl (hp.trans_le hx.1) hp).trans hz
  have hc : ContinuousOn (rate y) (Icc r R) := by
    intro x hx
    have hu := hy x hx
    have hxp := hp.trans_le hx.1
    have h₀ := (y.du hxp).continuousAt
    apply ContinuousAt.continuousWithinAt
    unfold rate
    fun_prop (disch := positivity)
  have hi := hc.intervalIntegrable_of_Icc hrR (μ := volume)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hrR
    (f := fun s => Z.u s/y.u s) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => hd x (Ioo_subset_Icc_self hx)) hi]
  have hw (x : ℝ) (hx : x ∈ Icc r R) := (hy x hx).trans_le (ha x hx).1
  apply intervalIntegral.integral_mono_on hrR
    ((Reflecting.kernel_continuous hg hr hw).intervalIntegrable_of_Icc hrR) hi
  intro x hx
  have hxp := hp.trans_le hx.1
  have hu := hy x hx
  exact one_div_le_one_div_of_le (by positivity : 0 < h*x^2*y.u x^2)
    (mul_le_mul (mul_le_mul_of_nonneg_right (hf x hx) (sq_nonneg _))
      (pow_le_pow_left₀ hu.le (ha x hx).1 _) (sq_nonneg _) (mul_nonneg
        (hh.le.trans (hf x hx)) (sq_nonneg _)))

structure Trace (w : Wave g k (Ioi t)) (a h₁ K r u v z p : ℝ) : Prop where
  le : a ≤ r
  positive : ∀ x ∈ Icc a r, 0 < w.u x
  floor : 0 < u
  sign : v ≤ 0
  matchAt : ahead w r u v
  det : r^2*(u*p-v*z) = 1/K
  offset : a*(∫ x in a..r, kernel w x) ≤ 1/h₁+a*(z/u)

theorem first_trace (hg : Speed g t) (hk : 0 < k) (hle : k ≤ K) (hw : Reflecting w a)
    (ha : t < a) (hl : 0 ≤ l) (hla : l ≤ a) (haR : a ≤ R)
    (hlR : l < R) (hh : 0 < h) (hf : ∀ x ∈ Icc a R, h ≤ g x)
    (hd : K*(R-l)/h ≤ 2.81) (hu : 0 < stepU l R K h 1 0) :
    Trace w a h K R (stepU l R K h 1 0) (stepV l R K h 1 0)
      (startZ l R K h) (startP l R K h) := by
  have hp := hg.radius_pos ha
  have hR := hp.trans_le haR
  have hK := hk.trans_le hle
  let y := propagate l 1 0 hK hh
  let Z := companion l hK hh
  have hy (x : ℝ) (hx : x ∈ Icc a R) : 0 < y.u x :=
    propagate_pos hK hh hl hlR one_pos hd hu ⟨hla.trans hx.1,hx.2⟩ (hp.trans_le hx.1)
  have he : K*(a-l)/h ≤ 2.81 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_sub_right haR _) hK.le)
      hh.le).trans hd
  have hv := start_bounds hK hh hl hp hla he
  have hb : ahead w a (y.u a) (y.v a) := by
    unfold ahead
    rw [hw.1,hw.2,zero_mul,one_mul,zero_sub]
    exact ⟨hv.1.2,le_rfl,neg_nonneg.mpr hv.2⟩
  have hcmp := compare hg hk hle hh ha haR hf hb hy hv.2
  have hz : y.wronskian Z a = 1/K := companion_det hK hh hp l
  have hj := primitive hg hK hh ha haR hf hcmp hy hz
  have h₀ : -(1/h) ≤ a*(Z.u a/y.u a) :=
    start_offset hK hh hl hp hla he (hy a (left_mem_Icc.mpr haR))
  rw [← (at_end hK hh hl hlR 1 0).1,← (at_end hK hh hl hlR 1 0).2,
    ← (companion_end hK hh hR l).1,← (companion_end hK hh hR l).2]
  refine ⟨haR,fun x hx => (hy x hx).trans_le (hcmp x hx).1,hy R (right_mem_Icc.mpr haR),
    velocity hK le_rfl hp haR (fun _ _ => hh) hv.2 (fun x hx => (hy x hx).le),
    hcmp R (right_mem_Icc.mpr haR),companion_det hK hh hR l,?_⟩
  change _ ≤ 1/h + a*(Z.u R/y.u R)
  linarith only [h₀,mul_le_mul_of_nonneg_left hj hp.le]

end HawkingRadiation.Uniform.ColdWall.Slab
