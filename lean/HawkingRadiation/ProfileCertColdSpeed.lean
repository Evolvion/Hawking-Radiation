import HawkingRadiation.SignColdSpeed
import HawkingRadiation.FiniteLayerFamily
import HawkingRadiation.ChargedFamily

/-! # Uniform low-frequency hypotheses for the four lapse witnesses and RN

The positive lower bound at 21/20 uses the charge cap 99/100. At large
radius the exact electrovacuum tail gives a quadratic rather than linear
decay estimate for the integrated potential. No panel data are needed. -/

open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.ProfileCert
open Transfer FiniteLayer

variable {t τ L x r : ℝ} {e : Exterior}

private theorem speed_tail {μ ν : ℝ}
    (ht : 0 < t) (hm : μ ∈ Icc (0:ℝ) 8) (hn : ν ∈ Icc (0:ℝ) 1)
    (htail : ∀ r : ℝ, 50 ≤ r → e.g r = 1-μ/r+ν/r^2)
    {k : ℝ} (hk : 0 < k) (hw : t*k ≤ 1/1000000) (hz : k*x = 1/2) :
    Transfer.tail (thermal e t) x / k ≤ 1/1000 := by
  have hx : 50*t < x := by apply lt_of_mul_lt_mul_left _ hk.le; linarith
  have hx' : t < x := by linarith
  have hx₀ := ht.trans hx'
  let A (y : ℝ) := -5*t/y^2
  let V (y : ℝ) := 10*t/y^3
  have hd {y : ℝ} (hy : x ≤ y) : HasDerivAt A (V y) y := by
    have hp := hx₀.trans_le hy
    refine ((hasDerivAt_const _ (-5*t)).fun_div ((hasDerivAt_id' y).fun_pow 2)
      (by positivity)).congr_deriv ?_
    unfold V
    norm_num
    field_simp
    ring
  have hlim : Tendsto A atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num : (2:ℕ) ≠ 0))
  have hs : ∀ y ∈ Ioi x, HasDerivAt A (V y) y := fun _ hy => hd (mem_Ioi.mp hy).le
  have hc := (hd (y := x) le_rfl).continuousAt.continuousWithinAt (s := Ici x)
  have hi := integrableOn_Ioi_deriv_of_nonneg hc hs
    (fun y hy => by have := hx₀.trans (mem_Ioi.mp hy); unfold V; positivity) hlim
  have hv (y : ℝ) (hy : x < y) : Transfer.density (thermal e t) y ≤ V y := by
    have hp := hx₀.trans hy
    have hed : HasDerivAt (thermal e t) ((μ-2*ν*t/y)*t/y^2) y := by
      have he : thermal e t =ᶠ[𝓝 y] fun z => 1-μ*t/z+ν*t^2/z^2 := by
        filter_upwards [lt_mem_nhds hy] with z hz'
        have he' := (le_div_iff₀ ht).mpr (hx.trans hz').le
        rw [thermal,htail _ he',div_div_eq_mul_div,div_pow,div_div_eq_mul_div]
      refine HasDerivAt.congr_of_eventuallyEq ?_ he
      refine (((hasDerivAt_const _ (1:ℝ)).fun_sub
        ((hasDerivAt_const _ (μ*t)).fun_div (hasDerivAt_id' y) hp.ne')).fun_add
        ((hasDerivAt_const _ (ν*t^2)).fun_div ((hasDerivAt_id' y).fun_pow 2) (by positivity))).congr_deriv ?_
      norm_num
      field_simp
      ring
    have hu : |μ-2*ν*t/y| ≤ 10 := by
      have hb : (0:ℝ) ≤ 2*ν*t/y := by have := hn.1; positivity
      have hc' : 2*ν*t/y ≤ 2 := (div_le_iff₀ hp).mpr
        (by linarith only [mul_le_mul_of_nonneg_right hn.2 ht.le,hx',hy])
      exact abs_le.mpr ⟨by linarith only [hc',hm.1],by linarith only [hb,hm.2]⟩
    rw [Transfer.density,hed.deriv,abs_div,abs_mul,abs_of_pos ht,abs_of_pos (sq_pos_of_pos hp)]
    exact (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hu ht.le) (sq_nonneg _)) hp.le).trans_eq
      (by unfold V; field_simp)
  have hb := setIntegral_mono_on ((thermal_speed e ht).density_integrable hx')
    hi measurableSet_Ioi hv
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hc hs hi hlim,zero_sub] at hb
  refine (div_le_div_of_nonneg_right hb hk.le).trans ?_
  have he : -A x / k = 20*t*k := by
    unfold A
    field_simp
    nlinarith only [congrArg (fun y : ℝ => y^2) hz]
  rw [he]
  linarith only [hw]

private theorem speed_lower (p : Data) (hr : 1 ≤ r) :
    p.a^2*(1-1/r)*(1-(99/100)/r) ≤ p.model.g r := by
  let F (z : ℝ) := (p.A z)^2 * p.H p.profile z - p.a^2*(z-1)*(1-(99/100)/z)
  have hd {z : ℝ} (hz : 1 ≤ z) :
      HasDerivAt F (p.A z^2*(1-p.profile z/z^2) - p.a^2*(1-(99/100)/z^2)) z := by
    have hu := zero_lt_one.trans_le hz
    refine ((((p.dA z).fun_pow 2).fun_mul (p.solves.layer_dH hu)).fun_sub
      ((((hasDerivAt_id' z).sub_const 1).const_mul (p.a^2)).fun_mul
       ((hasDerivAt_const _ (1:ℝ)).fun_sub
         ((hasDerivAt_const _ ((99:ℝ)/100)).fun_div (hasDerivAt_id' z) hu.ne')))).congr_deriv ?_
    have ha := p.A_pos z
    norm_num
    field_simp
    ring
  have hm : MonotoneOn F (Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici _)
      (fun z hz => (hd hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd (interior_subset hz)).differentiableAt.differentiableWithinAt)
    intro z hz
    have hz' : 1 ≤ z := interior_subset hz
    rw [(hd hz').deriv]
    have hn : 0 ≤ 1-99/100 / z^2 := sub_nonneg.mpr
      ((div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hz'))).mpr
        (by linarith only [one_le_pow₀ (n := 2) hz']))
    exact sub_nonneg.mpr (mul_le_mul (pow_le_pow_left₀ p.apos.le (p.A_range z).1 _)
      (sub_le_sub_left (div_le_div_of_nonneg_right (p.solves.bounds z hz').2 (sq_nonneg _)) _)
      hn (sq_nonneg _))
  have hf := hm (show (1:ℝ) ∈ Ici 1 by simp) (show r ∈ Ici 1 from hr) hr
  have hH : 0 ≤ p.H p.profile r := by
    rcases hr.eq_or_lt with he|hl
    · rw [← he,Data.Solves.layer_H_one]
    exact (p.solves.layer_H_pos hl).le
  unfold F at hf
  rw [Data.Solves.layer_H_one, mul_zero, sub_self,mul_zero,zero_mul,sub_zero] at hf
  have h₁ := mul_le_mul_of_nonneg_right
    (show p.A r^2 ≤ p.A r by simpa [sq] using
      mul_le_mul_of_nonneg_left (p.A_range r).2 (p.A_pos r).le) hH
  change _ ≤ p.A r * (p.H p.profile r/r)
  have hp := zero_lt_one.trans_le hr
  rw [← mul_div_assoc,le_div_iff₀ hp]
  exact le_trans (le_of_eq (by field_simp)) ((sub_nonneg.mp hf).trans h₁)

private theorem cold_data {p : Data} (ht : 0 < t)
    (ha : 9/10 ≤ p.a) (hR : p.R ≤ 7) (hs : 997/1000 ≤ p.a ∨ p.R ≤ 11/10) :
    WaveCert.ColdSpeed (thermal p.model t) t := by
  let ν := p.profile p.R
  let μ := p.R+ν/p.R-p.H p.profile p.R
  have hn : ν ∈ Icc (0:ℝ) 1 :=
    ⟨(p.solves.bounds _ p.R_gt.le).1,(p.solves.bounds _ p.R_gt.le).2.trans (by norm_num)⟩
  have hh : 0 < p.H p.profile p.R := p.solves.layer_H_pos p.R_gt
  have hm : p.H p.profile p.R < p.R := by
    have hf := p.model.f_lt_one p.R_gt.le
    change p.H p.profile p.R/p.R < 1 at hf
    exact (div_lt_one p.R_pos).mp hf
  have hu : ν/p.R ≤ 1 := (div_le_iff₀ p.R_pos).mpr (by linarith [hn.2,p.R_gt])
  have hm' : μ ∈ Icc (0:ℝ) 8 := by
    have hν := div_nonneg hn.1 p.R_pos.le
    unfold μ
    exact ⟨by linarith,by linarith⟩
  have he (r : ℝ) (hr : 50 ≤ r) : p.model.g r = 1-μ/r+ν/r^2 := by
    obtain ⟨he,hf,_⟩ := p.solves.tail (show p.R ≤ r by linarith)
    rw [Data.model,Exterior.g,he,hf,one_mul]
  constructor
  · intro r hr
    rw [thermal,mul_div_cancel_left₀ _ ht.ne']
    have hp := hr.1
    have hl : 1/21 ≤ 1-1/r := by
      have : 0 < r := by linarith
      field_simp; linarith
    have hk : 2/35 ≤ 1-(99/100)/r := by
      have : 0 < r := by linarith
      field_simp; linarith
    refine le_trans ?_ (speed_lower p (by linarith))
    exact (by norm_num : (1:ℝ)/500 ≤ ((9:ℝ)/10)^2*(1/21)*(2/35)).trans
      (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) ha _) hl (by norm_num) (sq_nonneg _))
        hk (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith)))
  · intro r hr
    rw [thermal,mul_div_cancel_left₀ _ ht.ne']
    have hp : 0 < r := by linarith
    rcases hs with hs|hs
    · have h₁ : 49/50 ≤ 1-1/r := by field_simp; linarith
      have h₂ : 49/50 ≤ 1-(99/100)/r := by field_simp; linarith
      refine le_trans ?_ (speed_lower p (by linarith))
      exact (by norm_num : (19:ℝ)/20 ≤ ((997:ℝ)/1000)^2*(49/50)*(49/50)).trans
        (mul_le_mul (mul_le_mul (pow_le_pow_left₀ (by norm_num) hs _) h₁ (by norm_num) (sq_nonneg _))
          h₂ (by norm_num) (mul_nonneg (sq_nonneg _) (by linarith)))
    rw [he _ hr]
    exact le_add_of_le_of_nonneg ((le_sub_comm).mpr ((div_le_iff₀ hp).mpr
      (by unfold μ; linarith))) (div_nonneg hn.1 (sq_nonneg _))
  exact speed_tail ht hm' hn he

theorem cold_inside (ht : 0 < t) : WaveCert.ColdSpeed (thermal inside t) t :=
  cold_data (p := hot) ht (show 9/10 ≤ exp (-0.1) by linarith [add_one_le_exp (-0.1)])
    (by change (1.00015:ℝ) ≤ 7; norm_num) (.inr (by change (1.00015:ℝ) ≤ 11/10;norm_num))

theorem cold_outer (ht : 0 < t) (hL : L ∈ Icc (0:ℝ) 0.002) (hτ : τ ∈ Icc (0.056:ℝ) 0.0568) :
    WaveCert.ColdSpeed (thermal (outerModel L τ) t) t := by
  rw [outer_eq hL hτ]
  have ha : 997/1000 ≤ exp (-L) := by linarith [hL.2,add_one_le_exp (-L)]
  exact cold_data ht (show 9/10 ≤ exp (-L) by linarith)
    (by change (6.45:ℝ) ≤ 7; norm_num) (.inl ha)

theorem cold_charged (ht : 0 < t) (hτ : τ ∈ Ioc (0:ℝ) 1) :
    WaveCert.ColdSpeed (thermal (Charged.exterior τ) t) t := by
  have he : (Charged.exterior τ).g = Layer.RN τ := by
    funext y
    rw [Charged.exterior_eq hτ,Exterior.g]
    exact one_mul _
  have hl (r : ℝ) (a : ℝ) (ha : 0 ≤ a) (hr : 0 < r) (hu : a ≤ 1-1/r) :
      a*a ≤ thermal (Charged.exterior τ) t (t*r) := by
    rw [thermal,he,mul_div_cancel_left₀ _ ht.ne',Layer.RN]
    have hv := hu.trans (sub_le_sub_left
      (div_le_div_of_nonneg_right (show 1-τ ≤ 1 by linarith [hτ.1]) hr.le) 1)
    exact mul_le_mul hu hv ha (ha.trans hu)
  constructor
  · intro r hr
    have hp : 0 < r := by linarith [hr.1]
    exact (by norm_num : (1:ℝ)/500 ≤ 1/21*(1/21)).trans
      (hl r _ (by norm_num) hp (by field_simp; linarith [hr.1]))
  · intro r hr
    have hp : 0 < r := by linarith
    exact (by norm_num : (19:ℝ)/20 ≤ 49/50*(49/50)).trans
      (hl r _ (by norm_num) hp (by field_simp; linarith))
  refine speed_tail (μ := 2-τ) (ν := 1-τ) ht
    ⟨by linarith [hτ.2],by linarith [hτ.1]⟩
    ⟨by linarith [hτ.2],by linarith [hτ.1]⟩ ?_
  intro r hr
  rw [he,Layer.RN]
  have hp : 0 < r := by linarith
  field_simp
  ring

end HawkingRadiation.ProfileCert
