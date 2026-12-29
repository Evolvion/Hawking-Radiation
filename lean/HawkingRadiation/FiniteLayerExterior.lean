import HawkingRadiation.FiniteLayerExteriorFields
import HawkingRadiation.ExteriorClass

/-! # Exact charged regions and finite mass for a smooth lapse layer

Where the lapse is constant, B and r + B/r − H are constant.
The two endpoint values therefore fix the core and tail exactly.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data.Solves

variable {p : Data} {B : ℝ → ℝ} {r : ℝ}

private theorem layer_constant {v : ℝ → ℝ} {x y : ℝ} (hx : 0 < x)
    (hxy : x ≤ y) (hc : ContinuousOn v (Ioi 0))
    (hd : ∀ z ∈ Ioo x y, HasDerivAt v 0 z) : v y = v x := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (f' := fun _ => 0)
    hxy (hc.mono fun _ hz => hx.trans_le hz.1) hd intervalIntegrable_const
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

variable (h : p.Solves B)
include h

private theorem layer_electrovac {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (ha : ∀ z ∈ Ioo x y, deriv p.A z = 0) :
    B y = B x ∧ p.H B y = y + B x/y - (x + B x/x - p.H B x) := by
  have hb (z : ℝ) (hz : z ∈ Icc x y) : B z = B x := by
    refine layer_constant hx hz.1 h.cont.continuousOn ?_
    intro u hu
    refine (h.layer_dB (hx.trans hu.1)).congr_deriv ?_
    rw [ha u ⟨hu.1,hu.2.trans_le hz.2⟩,mul_zero,zero_div]
  refine ⟨hb y ⟨hxy,le_rfl⟩,?_⟩
  let G (z : ℝ) := z + B x/z - p.H B z
  have hc : ContinuousOn G (Ioi 0) :=
    (continuousOn_id.add (continuousOn_const.div continuousOn_id
      (fun _ hz => (mem_Ioi.mp hz).ne'))).sub h.layer_H_cont
  have hd (z : ℝ) (hz : z ∈ Ioo x y) : HasDerivAt G 0 z := by
    have hu := hx.trans hz.1
    refine (((hasDerivAt_id' z).fun_add
      ((hasDerivAt_const _ (B x)).fun_div (hasDerivAt_id' z) hu.ne')).fun_sub
      (h.layer_dH hu)).congr_deriv ?_
    rw [hb z ⟨hz.1.le,hz.2.le⟩,ha z hz]
    field_simp
    ring
  have he := layer_constant hx hxy hc hd
  dsimp only [G] at he
  linarith only [he]

theorem core_formula (hr : r ∈ Icc 1 p.lo) :
    B r = p.q ∧ p.H B r = (r-1)*(1-p.q/r) := by
  have hx := zero_lt_one.trans_le hr.1
  obtain ⟨hb,hh⟩ := h.layer_electrovac zero_lt_one hr.1
    (fun _ hz => p.dA_left (hz.2.trans_le hr.2))
  refine ⟨hb.trans h.layer_B_one,?_⟩
  rw [hh,h.layer_B_one,layer_H_one]
  field_simp
  ring

theorem tail_formula (hr : p.R ≤ r) :
    B r = B p.R ∧
    p.H B r = r+B p.R/r - (p.R+B p.R/p.R-p.H B p.R) :=
  h.layer_electrovac p.R_pos hr (fun _ hz => p.dA_right hz.1)

theorem charge (hr : 0 < r) : h.exterior.Q r = B r/r^2 := by
  rw [Exterior.Q,(h.fields r).2.2.1]
  field_simp

theorem core (hr : r ∈ Icc 1 p.lo) :
    h.exterior.f r = (1-1/r)*(1-p.q/r) ∧ h.exterior.A r = p.a ∧
    h.exterior.Q r = p.q/r^2 := by
  have hx := zero_lt_one.trans_le hr.1
  obtain ⟨hb,hh⟩ := h.core_formula hr
  refine ⟨?_,p.left _ hr.2,?_⟩
  · rw [(h.fields r).1,hh]
    field_simp
  · rw [h.charge hx,hb]

theorem tail (hr : p.R ≤ r) :
    h.exterior.f r = 1-(p.R+B p.R/p.R-p.H B p.R)/r+B p.R/r^2 ∧
    h.exterior.A r = 1 ∧ h.exterior.Q r = B p.R/r^2 := by
  have hx := p.R_pos.trans_le hr
  obtain ⟨hb,hh⟩ := h.tail_formula hr
  refine ⟨?_,p.right _ hr,?_⟩
  · rw [(h.fields r).1,hh]
    field_simp
    ring
  · rw [h.charge hx,hb]

theorem mass_limit : Tendsto h.exterior.M atTop (𝓝 (p.R+B p.R/p.R-p.H B p.R)) := by
  have hc : Tendsto (fun r : ℝ => B p.R/r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hu := hc.const_sub (p.R+B p.R/p.R-p.H B p.R)
  rw [sub_zero] at hu
  refine hu.congr' ?_
  filter_upwards [eventually_ge_atTop p.R] with r hr
  have hx := p.R_pos.trans_le hr
  rw [Exterior.M,(h.tail hr).1]
  field_simp
  ring

theorem asymptotic : h.exterior.asymptotic :=
  ⟨h.smooth.outside,_,h.mass_limit⟩

end HawkingRadiation.FiniteLayer.Data.Solves
