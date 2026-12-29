import HawkingRadiation.FreedomShellEnergy
import HawkingRadiation.Scattering

/-! # Agreement between spherical scattering and the zeroth angular mode -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

open Angular HawkingRadiation.Uniform Transfer

namespace Sphere

variable {e : Exterior} {t a k r : ℝ} {g : ℝ → ℝ} {P Q : Solution g k (Ioi t)}

def components (P : Solution g k (Ioi t)) (X : Wave g k (Ioi t)) (a : ℝ) :=
  k^2*(X.wronskian P.im a ^ 2 + P.re.wronskian X a ^ 2)

lemma right_limit (ho : Outgoing P) (ht : 0 < t) (ha : t < a) (X : Wave g k (Ioi t)) :
    Tendsto (fun r => k^2*X.freeEnergy r) atTop (𝓝 (components P X a)) := by
  refine ((ho.mix_tendsto (X.wronskian P.im a) (P.re.wronskian X a)).const_mul (k^2)).congr' ?_
  filter_upwards [eventually_gt_atTop t] with r hr
  obtain ⟨hu,hv⟩ := ho.expand ht.le ha X hr
  simp only [Wave.freeEnergy,Wave.Y,Wave.Z,hu,hv]

def column (ht : 0 < t) (X : Wave (thermal e t) k (Ioi t)) (s : ℝ) :
    Mode e 0 (t*k) where
  u r := s*X.u (t*r)
  q r := s*(k/t)*((t*r)^2*X.v (t*r))
  du r hr := by
    have hg : thermal e t (t*r) = e.g r := by rw [thermal,mul_div_cancel_left₀ _ ht.ne']
    have hv : t*r ∈ Ioi t := lt_mul_of_one_lt_right ht hr
    refine (((X.du hv).comp r ((hasDerivAt_id' r).const_mul t)).const_mul s).congr_deriv ?_
    have hr' := zero_lt_one.trans hr
    rw [hg]
    field_simp
  dq r hr := by
    have hg : thermal e t (t*r) = e.g r := by rw [thermal,mul_div_cancel_left₀ _ ht.ne']
    have hv : t*r ∈ Ioi t := lt_mul_of_one_lt_right ht hr
    refine (((X.dflux hv).comp r ((hasDerivAt_id' r).const_mul t)).const_mul
      (s*(k/t))).congr_deriv ?_
    rw [hg]
    field_simp
    ring

variable {U V : Solution (thermal e t) k (Ioi t)}

lemma signed_right (ht : 0 < t) (hk : 0 < k) (X : Wave (thermal e t) k (Ioi t))
    {s : ℝ} (hs : s^2=1) (_hr : 0 < r) :
    (column ht X s).right r = k^2*X.freeEnergy (t*r) := by
  have hg : thermal e t (t*r) = e.g r := by rw [thermal,mul_div_cancel_left₀ _ ht.ne']
  have hp : (column ht X s).p r = s*(k*X.Z (t*r)) := by
    simp only [Mode.p,column,Wave.Z,hg]
    field_simp
  have hy : (t*k)*(column ht X s).y r = s*(k*X.Y (t*r)) := by
    simp only [Mode.y,column,Wave.Y]; ring
  rw [Mode.right,hp,← mul_pow,hy,mul_pow,hs,mul_pow s,hs,Wave.freeEnergy]
  ring

lemma as_scattering (ho : Outgoing U) (hi : Incoming V) (ht : 0 < t) (hk : 0 < k)
    (ha : t < a) :
    Nonempty (Scattering e 0 (t*k) (components U V.re a+components U V.im a)) := by
  refine ⟨column ht V.re 1,column ht V.im (-1),?_,?_,?_⟩
  · intro r hr
    have hr' := zero_lt_one.trans hr
    have he := hi.area ht (lt_mul_of_one_lt_right ht hr)
    simp only [wedge,Solution.field,Solution.velocity] at he
    simp only [Mode.flux,column]
    field_simp at he ⊢
    linear_combination -he
  · have hh : Tendsto (fun r : ℝ => t*r) (𝓝[>] 1) (𝓝[>] t) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
      · simpa only [mul_one] using
          (show Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) from nhdsWithin_le_nhds).const_mul t
      filter_upwards [self_mem_nhdsWithin] with r hr using lt_mul_of_one_lt_right ht hr
    have he := (((FreeEnd.trace hi).comp hh).const_mul ((t*k)^2))
    rw [mul_comm _ (2:ℝ)] at he
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' := zero_lt_one.trans (mem_Ioi.mp hr)
    simp only [Function.comp_apply,Complex.normSq_apply,Solution.field,Solution.velocity,
      Mode.left,Mode.v,column]
    field_simp
    ring
  · have hh := tendsto_id.atTop_mul_const ht
    have he := ((right_limit ho ht ha V.re).add (right_limit ho ht ha V.im)).comp hh
    refine he.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [signed_right ht hk V.re (by norm_num : (1:ℝ)^2=1) hr,
      signed_right ht hk V.im (by norm_num : (-1:ℝ)^2=1) hr]
    simp only [Function.comp_apply,id_eq,mul_comm r t]

lemma inverse (ho : Outgoing P) (hi : Incoming Q) (ht : 0 < t) (hk : 0 < k) (ha : t < a) :
    (P.D Q a)⁻¹ = components P Q.re a+components P Q.im a+2*(t*k)^2 := by
  rw [ho.inverse_spectrum hi ht hk ha]
  simp only [components,Wave.wronskian,rowNorm,Solution.F,Solution.B,Solution.field,Solution.velocity,
    Complex.mul_re,Complex.mul_im,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem agreement (e : Exterior) (hk : 0 < k) :
    exteriorSpectrum e k = D (spectrum e) 0 (horizonScale e*k) := by
  have ht := horizonScale_pos e
  obtain ⟨P,Q,ho,hi,a,ha,he⟩ := exteriorSpectrum_physical e k hk
  obtain ⟨z⟩ := as_scattering ho hi ht hk ha
  have hw := mul_pos ht hk
  obtain ⟨q⟩ := scattering e 0 hw
  rw [he,← inv_inj, inverse ho hi ht hk ha,z.unique q hw]
  simp only [D,Angular.spectrum,show eigen 0 = 0 by norm_num [eigen]]
  simp only [div_right_comm _ _ (4*(horizonScale e*k)^2),div_self (by positivity :
    (4*(horizonScale e*k)^2:ℝ) ≠ 0),one_div,inv_inv]

end Sphere
end HawkingRadiation.Freedom
