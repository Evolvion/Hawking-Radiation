import HawkingRadiation.SlabDamping
import HawkingRadiation.SlabBand

/-!
# Quantitative Planck gain for a slow slab

A single resolvent in the Euler product turns truncated Laplace tests of
the original heat difference into short-time heat tests of a new spectral
difference. The signed band comparison then gives the strict Planck gain.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {B a c d θ : ℝ} {f N S v w : ℝ → ℝ}

private def joint (f : ℝ → ℝ) (c d k u : ℝ) :=
  f k * exp (-d*k^2) * exp (-((1/c)+k^2)*u + d*k^2)

private theorem joint_integrable (hf : Positive f) (hc : 0 < c) (hd : 0 < d) :
    Integrable (Function.uncurry (joint f c d))
      ((volume.restrict (Ioi 0)).prod (volume.restrict (Ioi d))) := by
  have hi := (hf d hd).1.integrable
  apply (hi.mul_prod (integrableOn_exp_mul_Ioi
    (neg_lt_zero.mpr (by positivity : 0 < 1/c)) d).integrable).mono
  · exact hi.aestronglyMeasurable.comp_fst.mul
      (Measurable.aestronglyMeasurable (by fun_prop))
  · filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (ae_restrict_mem measurableSet_Ioi)] with z hz
    have hu : d < z.2 := hz
    simp only [Function.uncurry,joint,norm_mul,norm_of_nonneg (exp_pos _).le]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [exp_le_exp]
    linarith only [mul_nonneg (sq_nonneg z.1) (sub_nonneg.mpr hu.le)]

private theorem joint_u (f : ℝ → ℝ) (d k : ℝ) (hc : 0 < c) :
    (∫ u in Ioi d, joint f c d k u) =
      c * exp (-(1/c*d)) * (f k * (1/(1+c*k^2)) * exp (-d*k^2)) := by
  have he (u : ℝ) : joint f c d k u = f k * exp (-(1/c+k^2)*u) := by
    unfold joint
    rw [mul_assoc, ← exp_add]
    ring_nf
  simp_rw [he]
  have hp : 0 < 1/c+k^2 := by positivity
  have hq : 0 < 1+c*k^2 := by positivity
  rw [integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr hp),neg_div_neg_eq,
    show -(1/c+k^2)*d = -(1/c*d) + -d*k^2 by ring,exp_add]
  field_simp

private theorem joint_k (f : ℝ → ℝ) (c d u : ℝ) :
    (∫ k in Ioi 0, joint f c d k u) =
      exp (-(1/c*u)) * ∫ k in Ioi 0, f k * exp (-u*k^2) := by
  rw [← integral_const_mul]
  congr 1
  ext k
  unfold joint
  rw [mul_assoc,← exp_add,mul_left_comm,← exp_add]
  ring_nf

theorem cut_identity (hf : Positive f) (hc : 0 < c) (hd : 0 < d) :
    (∫ u in Ioi 0, cut (1/c) d u * ((2/π) * ∫ k in Ioi 0, f k * exp (-u*k^2))) =
      (2/π) * (c * exp (-(1/c*d)) *
        ∫ k in Ioi 0, f k * (1/(1+c*k^2)) * exp (-d*k^2)) := by
  simp only [cut,← indicator_mul_left (Ioi d)
    (fun z => exp (-(1/c*z))) (fun u => (2/π)*(∫ k in Ioi 0, f k * exp (-u*k^2))),setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hd.le)]
  simp_rw [mul_left_comm _ (2/π)]
  rw [integral_const_mul]
  simp_rw [← joint_k f c d]
  rw [← integral_integral_swap (joint_integrable hf hc hd)]
  simp_rw [joint_u _ _ _ hc,integral_const_mul]

private def spectrum (N S : ℝ → ℝ) (k : ℝ) := N k*k^2 - S k*k^2

private theorem diagonal_sub
    (hi : IntegrableOn (fun k => N k * weight k) (Ioi 0))
    (hj : IntegrableOn (fun k => S k * weight k) (Ioi 0)) {u : ℝ} (hu : 0 < u) :
    diagonal N u - diagonal S u =
      (2/π) * ∫ k in Ioi 0, spectrum N S k * exp (-u*k^2) := by
  simp only [diagonal,spectrum,sub_mul]
  rw [integral_sub (gaussian_integrable hi hu) (gaussian_integrable hj hu),mul_sub]

private theorem spectrum_positive
    (hi : IntegrableOn (fun k => N k * weight k) (Ioi 0))
    (hj : IntegrableOn (fun k => S k * weight k) (Ioi 0))
    (ho : ∀ u, 0 < u → diagonal S u ≤ diagonal N u) : Positive (spectrum N S) := by
  intro u hu
  constructor
  · simp only [spectrum,sub_mul]
    exact (gaussian_integrable hi hu).sub (gaussian_integrable hj hu)
  · have hh := sub_nonneg.mpr (ho u hu)
    rw [diagonal_sub hi hj hu] at hh
    exact nonneg_of_mul_nonneg_right hh (by positivity)

private def filtered (N S : ℝ → ℝ) (k : ℝ) := spectrum N S k * (1/(1+c₀*k^2))

private theorem filtered_eq (N S : ℝ → ℝ) (k : ℝ) :
    filtered N S k * remainder k = (π^4/15) * (N k * weight k - S k * weight k) := by
  have hc := c₀_pos
  have hh : 1+c₀*k^2 ≠ 0 := by positivity
  rw [filtered,remainder,mul_assoc,← mul_assoc (1/_),one_div,inv_mul_cancel₀ hh,one_mul]
  unfold spectrum weight Spectrum.p planck
  field_simp

/-- Only the two original diagonal spectral representations and finite
Planck powers are inputs. The constant depends solely on the slab radius. -/
theorem planck_gain (hB : 0 < B) :
    ∃ C > 0, ∀ {a θ : ℝ} {v w S N : ℝ → ℝ}, SlowSlab a B θ v w →
      Represents a v (diagonal S) → Represents a w (diagonal N) →
      IntegrableOn (fun k => S k * weight k) (Ioi 0) →
      IntegrableOn (fun k => N k * weight k) (Ioi 0) →
      C*θ ≤ (∫ k in Ioi 0, N k * weight k) - ∫ k in Ioi 0, S k * weight k := by
  have hc := c₀_pos
  obtain ⟨α,hα,b,hb,hg⟩ := heat_gain hB (by positivity : 0 < 1/c₀)
  obtain ⟨q,hq,hq'⟩ := strict_multiplier hα
  let L := (2/π)*c₀
  have hL : 0 < L := by unfold L; positivity
  refine ⟨(q*(b/L))/(π^4/15),by positivity,?_⟩
  intro a θ v w S N s hS hN hj hi
  have ho := (continuous_speed_order s.left s.base s.actual
    (fun r hr => zero_lt_one.trans_le (s.lower r hr)) s.le hS hN hj hi).1
  have hf := spectrum_positive hi hj ho
  have hp : Positive (filtered N S) := (Multiplier.resolvent hc.le).preserve hf
  have hz : 0 ≤ b*θ/L := div_nonneg (mul_nonneg hb.le s.nonneg) hL.le
  have hu : IntegrableOn (fun k => filtered N S k * remainder k) (Ioi 0) := by
    simp_rw [filtered_eq]
    exact (hi.integrable.sub hj.integrable).const_mul _
  have hh := hq' hz hp hu (by
    intro d hd hd'
    have hm := hg s hS hN ho d hd'
    have he := cut_identity hf hc hd
    rw [setIntegral_congr_fun measurableSet_Ioi
      (show EqOn (fun u => cut (1/c₀) d u * (diagonal N u - diagonal S u))
        (fun u => cut (1/c₀) d u * ((2/π) *
          ∫ k in Ioi 0, spectrum N S k * exp (-u*k^2))) (Ioi 0) from
        fun u hu => by simp only [diagonal_sub hi hj hu]), he] at hm
    rw [div_le_iff₀ hL]
    refine hm.trans ?_
    have h₀ := mul_nonneg hL.le (hp d hd).2
    have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr
      (show 0 ≤ 1/c₀*d by positivity))
    refine le_trans ?_ ((mul_le_of_le_one_left h₀ h₁).trans (mul_comm _ _).le)
    unfold L filtered
    exact le_of_eq (by ring))
  simp_rw [filtered_eq] at hh
  rw [integral_const_mul,integral_sub hi hj] at hh
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  rw [mul_comm _ (π^4/15),mul_assoc,div_mul_eq_mul_div]
  exact hh

end HawkingRadiation.Heat.Slab
