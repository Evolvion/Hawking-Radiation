import HawkingRadiation.AngularExtended

/-! # Incident-wave normalization

For the complex solution X−iY, the incoming projection is
(φ+iφ'/w)/2 at the horizon, and (rφ+i(rφ)'/w)/2 at infinity.
Here the prime denotes optical differentiation. Their squared moduli
identify the canonical coefficient with the physical transmission. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

def incoming (w a b p q : ℝ) := ((w*a+q)^2+(w*b-p)^2)/(4*w^2)
def outgoing (w a b p q : ℝ) := ((w*a-q)^2+(w*b+p)^2)/(4*w^2)

namespace Scattering

variable {e : Exterior} {Λ w B : ℝ} (z : Scattering e Λ w B)

def transmitted (r : ℝ) :=
  incoming w (z.re.u r) (z.im.u r) (z.re.v r) (z.im.v r)

def leaking (r : ℝ) :=
  outgoing w (z.re.u r) (z.im.u r) (z.re.v r) (z.im.v r)

def incident (r : ℝ) :=
  incoming w (z.re.y r) (z.im.y r) (z.re.p r) (z.im.p r)

def reflected (r : ℝ) :=
  outgoing w (z.re.y r) (z.im.y r) (z.re.p r) (z.im.p r)

theorem transmitted_limit (hw : 0 < w) :
    Tendsto z.transmitted (𝓝[>] 1) (𝓝 1) ∧ Tendsto z.leaking (𝓝[>] 1) (𝓝 0) := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have he := (tendsto_const_nhds (x := 2*w^2)).div (hr.pow 2) (by norm_num)
  rw [one_pow,div_one] at he
  constructor
  · have hh := (z.horizon.add he).div_const (4*w^2)
    rw [show (2*w^2+2*w^2)/(4*w^2) = 1 by field_simp; ring] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have h := z.flux r hr'
    unfold Mode.flux at h
    simp only [transmitted,incoming,Mode.left,Mode.v,Pi.div_apply]
    apply congrArg (· / (4*w^2))
    simp only [div_eq_mul_inv]
    linear_combination -(2*w*(r^2)⁻¹)*h
  · have hh := (z.horizon.sub he).div_const (4*w^2)
    rw [sub_self,zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have h := z.flux r hr'
    unfold Mode.flux at h
    simp only [leaking,outgoing,Mode.left,Mode.v,Pi.div_apply]
    apply congrArg (· / (4*w^2))
    simp only [div_eq_mul_inv]
    linear_combination (2*w*(r^2)⁻¹)*h

theorem incident_limit :
    Tendsto z.incident atTop (𝓝 ((B+2*w^2)/(4*w^2))) ∧
      Tendsto z.reflected atTop (𝓝 ((B-2*w^2)/(4*w^2))) := by
  constructor
  · refine ((z.infinity.add_const (2*w^2)).div_const (4*w^2)).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have h := (z.re.flux_p z.im hr).trans (z.flux r hr)
    unfold incident incoming Mode.right
    apply congrArg (· / (4*w^2))
    linear_combination -2*w*h
  · refine ((z.infinity.sub_const (2*w^2)).div_const (4*w^2)).congr' ?_
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have h := (z.re.flux_p z.im hr).trans (z.flux r hr)
    unfold reflected outgoing Mode.right
    apply congrArg (· / (4*w^2))
    linear_combination 2*w*h

theorem flux_ratio {l : ℕ} (X : Scattering e (eigen l) w B) (hw : 0 < w) :
    Tendsto (fun r => X.transmitted (1+1/r)/X.incident r)
      atTop (𝓝 ((spectrum e).Γ l w)) := by
  obtain ⟨Y⟩ := scattering e (eigen l) hw
  have hr : Tendsto (fun r : ℝ => 1+1/r) atTop (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [one_div,add_zero] using
        (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_add 1
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    exact lt_add_of_pos_right (1:ℝ) (one_div_pos.mpr hr)
  have hp := (show 0 < 2*w^2 by positivity).trans_le X.lower
  have hu := ((X.transmitted_limit hw).1.comp hr).div X.incident_limit.1 (by positivity)
  rw [one_div,inv_div] at hu
  change Tendsto _ _ (𝓝 (4*w^2/(energy e (eigen l) w + 2*w^2)))
  rw [← X.unique Y hw]
  exact hu

end Scattering
end HawkingRadiation.Angular
