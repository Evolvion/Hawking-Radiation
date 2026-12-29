import HawkingRadiation.FiniteLayerData

/-! # Affine dependence on temperature for a fixed smooth lapse -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section
namespace HawkingRadiation.FiniteLayer

namespace Interpolation
variable {p l h : Data} {B C : ℝ → ℝ} {w r : ℝ}

def blend (w : ℝ) (B C : ℝ → ℝ) (x : ℝ) := (1-w)*B x + w*C x

def density (p : Data) (B : ℝ → ℝ) (x : ℝ) := p.A x ^ 2 * (1-B x/x^2)
def src (p : Data) (B : ℝ → ℝ) (x : ℝ) := (x^2-5*x*p.H B x)*deriv p.A x

theorem positive_interval (hr : 0 < r) : uIcc (1:ℝ) r ⊆ Ioi 0 :=
  fun _ hx => lt_of_lt_of_le (lt_min zero_lt_one hr) hx.1

theorem density_continuous (p : Data) (hb : Continuous B) :
    ContinuousOn (density p B) (Ioi 0) := by
  refine (p.smooth.continuous.continuousOn.pow 2).mul
    (continuousOn_const.sub (hb.continuousOn.div (continuousOn_id.pow 2) ?_))
  exact fun _ hx => (sq_pos_of_pos (mem_Ioi.mp hx)).ne'

theorem H_continuous (p : Data) (hb : Continuous B) :
    ContinuousOn (p.H B) (Ioi 0) := by
  have hc := density_continuous p hb
  intro x hx
  have hd := intervalIntegral.integral_hasDerivAt_right
    (hc.mono (positive_interval hx)).intervalIntegrable
    (hc.stronglyMeasurableAtFilter isOpen_Ioi x hx) (hc.continuousAt (lt_mem_nhds hx))
  exact (hd.continuousAt.div ((p.smooth.continuous.continuousAt).pow 2)
    (sq_pos_of_pos (p.A_pos _)).ne').continuousWithinAt

theorem src_continuous (p : Data) (hb : Continuous B) :
    ContinuousOn (src p B) (Ioi 0) :=
  ((continuousOn_id.pow 2).sub ((continuousOn_const.mul continuousOn_id).mul
    (H_continuous p hb))).mul p.deriv_smooth.continuous.continuousOn

theorem integral_blend {u v f : ℝ → ℝ} (hu : ContinuousOn u (Ioi 0))
    (hv : ContinuousOn v (Ioi 0)) (hr : 0 < r)
    (he : ∀ x : ℝ, 0 < x → f x = (1-w)*u x + w*v x) :
    (∫ x in (1:ℝ)..r, f x) =
      (1-w)*(∫ x in (1:ℝ)..r, u x) + w*(∫ x in (1:ℝ)..r, v x) := by
  have hs := positive_interval hr
  have hi : IntervalIntegrable (fun x => (1-w)*u x) volume 1 r :=
    (continuousOn_const.mul (hu.mono hs)).intervalIntegrable
  have hj : IntervalIntegrable (fun x => w*v x) volume 1 r :=
    (continuousOn_const.mul (hv.mono hs)).intervalIntegrable
  rw [← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  exact intervalIntegral.integral_congr (fun _ hx => he _ (hs hx))

theorem H_blend (hl : p.A = l.A) (hh : p.A = h.A) (hb : Continuous B)
    (hc : Continuous C) (w : ℝ) (hr : 0 < r) :
    p.H (blend w B C) r = (1-w)*l.H B r + w*h.H C r := by
  have he (x : ℝ) (_ : 0 < x) : density p (blend w B C) x =
      (1-w)*density l B x + w*density h C x := by
    unfold density blend
    rw [← hl,← hh]
    ring
  change (∫ x in (1:ℝ)..r, density p (blend w B C) x) / p.A r ^ 2 =
    (1-w)*((∫ x in (1:ℝ)..r, density l B x)/l.A r^2) +
      w*((∫ x in (1:ℝ)..r, density h C x)/h.A r^2)
  rw [integral_blend (density_continuous l hb) (density_continuous h hc) hr he,← hl,← hh]
  ring

theorem solves_blend (hl : p.A = l.A) (hh : p.A = h.A)
    (hw : w ∈ Icc (0:ℝ) 1) (hq : p.q = (1-w)*l.q+w*h.q)
    (hb : l.Solves B) (hc : h.Solves C) :
    p.Solves (blend w B C) := by
  refine ⟨(continuous_const.mul hb.cont).add (continuous_const.mul hc.cont),?_,?_⟩
  · intro r hr
    have he (x : ℝ) (hx : 0 < x) : src p (blend w B C) x =
        (1-w)*src l B x + w*src h C x := by
      unfold src
      rw [H_blend hl hh hb.cont hc.cont w hx,← hl,← hh]
      ring
    change (1-w)*B r + w*C r =
      (p.a*p.q + ∫ x in (1:ℝ)..r, src p (blend w B C) x)/p.A r
    rw [hb.fixed r hr,hc.fixed r hr,integral_blend (src_continuous l hb.cont)
      (src_continuous h hc.cont) hr he]
    change (1-w)*((l.a*l.q + ∫ x in (1:ℝ)..r, src l B x)/l.A r) +
      w*((h.a*h.q + ∫ x in (1:ℝ)..r, src h C x)/h.A r) = _
    rw [hq,← p.A_one,← l.A_one,← h.A_one,← hl,← hh]
    ring
  intro r hr
  exact convex_Icc (0:ℝ) (99/100) (hb.bounds r hr) (hc.bounds r hr)
    (sub_nonneg.mpr hw.2) hw.1 (sub_add_cancel _ _)

end Interpolation
end HawkingRadiation.FiniteLayer
