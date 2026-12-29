import HawkingRadiation.FiniteLayerData

/-! # Regularity of a finite layer

The quadratures give a first-order system for the charge B and H = r f.
Differentiating that system inductively gives smoothness on r > 0,
including at both ends of the lapse transition and at the horizon.
-/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data.Solves

variable {p : Data} {B : ℝ → ℝ} {r : ℝ}

private theorem layer_primitive {v : ℝ → ℝ} (hv : ContinuousOn v (Ioi 0))
    (hr : 0 < r) :
    HasDerivAt (fun y => ∫ x in (1:ℝ)..y, v x) (v r) r :=
  intervalIntegral.integral_hasDerivAt_right
    (hv.mono (show uIcc (1:ℝ) r ⊆ Ioi 0 from fun _ hx =>
      lt_of_lt_of_le (lt_min zero_lt_one hr) hx.1)).intervalIntegrable
    (hv.stronglyMeasurableAtFilter isOpen_Ioi r hr) (hv.continuousAt (lt_mem_nhds hr))

private theorem layer_succ {n : ℕ} {u v : ℝ → ℝ}
    (hv : ContDiffOn ℝ n v (Ioi 0))
    (hd : ∀ x : ℝ, 0 < x → HasDerivAt u (v x) x) :
    ContDiffOn ℝ n.succ u (Ioi 0) := by
  rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
  refine ⟨fun x hx => (hd x hx).differentiableAt.differentiableWithinAt,?_,
    hv.congr fun x hx => (hd x hx).deriv⟩
  simp

variable (h : p.Solves B)
include h

omit h in
theorem layer_H_one : p.H B 1 = 0 := by
  simp [Data.H]

theorem layer_B_one : B 1 = p.q := by
  rw [h.fixed _ zero_lt_one,Data.update,intervalIntegral.integral_same,add_zero,p.A_one]
  exact mul_div_cancel_left₀ _ p.apos.ne'

private theorem layer_source_cont :
    ContinuousOn (fun x => p.A x^2 * (1-B x/x^2)) (Ioi 0) :=
  (p.smooth.continuous.continuousOn.pow 2).mul (continuousOn_const.sub
    (h.cont.continuousOn.div (continuousOn_id.pow 2)
      (fun _ hx => (sq_pos_of_pos (mem_Ioi.mp hx)).ne')))

theorem layer_H_pos (hr : 1 < r) : 0 < p.H B r := by
  have hp (x : ℝ) (hx : 1 ≤ x) : 0 < p.A x^2 * (1-B x/x^2) := by
    refine mul_pos (sq_pos_of_pos (p.A_pos x)) (sub_pos.mpr ?_)
    rw [div_lt_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hx)),one_mul]
    exact (h.bounds _ hx).2.trans_lt
      ((by norm_num : (99:ℝ)/100 < 1).trans_le (one_le_pow₀ hx))
  refine div_pos (intervalIntegral.integral_pos hr (h.layer_source_cont.mono ?_)
    (fun x hx => (hp x hx.1.le).le) ⟨1,⟨le_rfl,hr.le⟩,hp _ le_rfl⟩)
    (sq_pos_of_pos (p.A_pos r))
  exact fun _ hx => zero_lt_one.trans_le hx.1

theorem layer_dH (hr : 0 < r) :
    HasDerivAt (p.H B) (1-B r/r^2 - 2*p.H B r*deriv p.A r/p.A r) r := by
  have ha := p.A_pos r
  refine ((layer_primitive h.layer_source_cont hr).fun_div
    ((p.dA r).fun_pow 2) (sq_pos_of_pos ha).ne').congr_deriv ?_
  simp only [Data.H,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  field_simp

theorem layer_H_cont : ContinuousOn (p.H B) (Ioi 0) :=
  fun _ hr => (h.layer_dH hr).continuousAt.continuousWithinAt

theorem layer_dB (hr : 0 < r) :
    HasDerivAt B ((r^2-5*r*p.H B r-B r)*deriv p.A r/p.A r) r := by
  have hc : ContinuousOn (fun x => (x^2-5*x*p.H B x)*deriv p.A x) (Ioi 0) :=
    ((continuousOn_id.pow 2).sub ((continuousOn_const.mul continuousOn_id).mul
      h.layer_H_cont)).mul p.deriv_smooth.continuous.continuousOn
  have he : B =ᶠ[𝓝 r] p.update B := by
    filter_upwards [lt_mem_nhds hr] with x hx using h.fixed _ hx
  have ha := p.A_pos r
  refine HasDerivAt.congr_of_eventuallyEq ?_ he
  refine (((layer_primitive hc hr).const_add (p.a*p.q)).fun_div
    (p.dA r) ha.ne').congr_deriv ?_
  rw [h.fixed r hr,Data.update]
  field_simp


private theorem layer_Cn (n : ℕ) :
    ContDiffOn ℝ n B (Ioi 0) ∧ ContDiffOn ℝ n (p.H B) (Ioi 0) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero,contDiffOn_zero]
    exact ⟨h.cont.continuousOn,h.layer_H_cont⟩
  | succ n ih =>
    obtain ⟨hb,hh⟩ := ih
    have ha : ContDiffOn ℝ n p.A (Ioi 0) := p.smooth.contDiffOn.of_le (by simp)
    have hd : ContDiffOn ℝ n (deriv p.A) (Ioi 0) := p.deriv_smooth.contDiffOn.of_le (by simp)
    have hq := hb.div (contDiffOn_id.pow 2)
      (fun _ hx => (sq_pos_of_pos (mem_Ioi.mp hx)).ne')
    have hB : ContDiffOn ℝ n (fun x => (x^2-5*x*p.H B x-B x)*deriv p.A x/p.A x) (Ioi 0) :=
      ((((contDiffOn_id.pow 2).sub ((contDiffOn_const.mul contDiffOn_id).mul hh)).sub hb).mul
        hd).div ha (fun _ _ => (p.A_pos _).ne')
    have hH : ContDiffOn ℝ n (fun x => 1-B x/x^2-2*p.H B x*deriv p.A x/p.A x) (Ioi 0) :=
      (contDiffOn_const.sub hq).sub (((contDiffOn_const.mul hh).mul hd).div ha
        (fun _ _ => (p.A_pos _).ne'))
    exact ⟨layer_succ hB (fun _ hx => h.layer_dB hx),
      layer_succ hH (fun _ hx => h.layer_dH hx)⟩

theorem layer_B_smooth : ContDiffOn ℝ ∞ B (Ioi 0) :=
  contDiffOn_infty.mpr (fun n => (h.layer_Cn n).1)

theorem layer_H_smooth : ContDiffOn ℝ ∞ (p.H B) (Ioi 0) :=
  contDiffOn_infty.mpr (fun n => (h.layer_Cn n).2)

end HawkingRadiation.FiniteLayer.Data.Solves
