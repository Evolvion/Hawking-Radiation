import HawkingRadiation.TraceLimit
import HawkingRadiation.TraceGeometry
import HawkingRadiation.ExteriorClass

/-! # Truncate a smooth exterior at two finite thermal radii -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

variable {e : Exterior} {a b c d t : ℝ}

def density (e : Exterior) (R : ℝ) :=
  thermal e (horizonScale e) R / R^2

theorem density_integrable (e : Exterior) :
    IntegrableOn (density e) (Ioi (horizonScale e)) := by
  have ht := horizonScale_pos e
  have hh := integrableOn_Ioi_comp_mul_left_iff (density e) 1 ht
  rw [mul_one] at hh
  refine hh.mp (((integrated_speed_integrable e).div_const ((horizonScale e)^2)).congr ?_)
  filter_upwards with r
  simp only [density,thermal,mul_div_cancel_left₀ _ ht.ne']
  rw [mul_pow,div_div, mul_comm]

theorem density_integral (e : Exterior) :
    (∫ R in Ioi (horizonScale e), density e R) =
      (∫ r in Ioi 1, e.g r/r^2) / horizonScale e := by
  have ht := horizonScale_pos e
  have hh := integral_comp_mul_left_Ioi' (density e) 1 ht
  rw [mul_one,smul_eq_mul] at hh
  rw [← hh,← integral_const_mul,← integral_div]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro r _
  simp only [density,thermal,mul_div_cancel_left₀ _ ht.ne']
  rw [mul_pow]
  field_simp

structure Piece (e : Exterior) (a b : ℝ) where
  lead : FiniteLead (horizonScale e)
  start : horizonScale e < a
  order : a ≤ b
  first : lead.B = a
  last : lead.X = b
  coeff : lead.g = thermal e (horizonScale e)

def piece (ha : horizonScale e < a) (hab : a ≤ b) : Piece e a b :=
  let ht := horizonScale_pos e
  let hf := finite_truncation (thermal_speed e ht) ha hab (thermal_envelope e ht)
  ⟨hf.choose,ha,hab,hf.choose_spec.1,hf.choose_spec.2.1,hf.choose_spec.2.2⟩

namespace Piece

variable (p : Piece e a b)

def loss (k : ℝ) := -log (p.lead.transmission k)

def cost := ∫ k in Ioi 0, p.loss k

theorem loss_nonneg (k : ℝ) : 0 ≤ p.loss k :=
  neg_nonneg.mpr (log_nonpos (p.lead.range k).1.le (p.lead.range k).2)

theorem loss_integrable : IntegrableOn p.loss (Ioi 0) :=
  p.lead.loss_integrable (horizonScale_pos _)

theorem exact_cost (he : e.regularOutside) :
    p.cost = π/2 * ∫ R in Ioc a b, density e R := by
  have ht := horizonScale_pos e
  have hs := thermal_speed e ht
  have hu (x : ℝ) (hx : x ∈ Icc p.lead.B p.lead.X) : horizonScale e < x :=
    p.start.trans_le (p.first ▸ hx.1)
  have hc : ContinuousOn p.lead.g (Icc p.lead.B p.lead.X) := by
    rw [p.coeff]
    exact fun x hx => (hs.diff (hu x hx)).continuousAt.continuousWithinAt
  have hp (x : ℝ) (hx : x ∈ Icc p.lead.B p.lead.X) : 0 < p.lead.g x := by
    rw [p.coeff]
    exact hs.pos (hu x hx)
  let t := horizonScale e
  let G (x : ℝ) := e.A (x/t)*(1-e.f (x/t)-e.E (x/t)+e.P (x/t))/x
  have hG : ContinuousOn G (Icc p.lead.B p.lead.X) := by
    have hi : ContinuousOn (fun x : ℝ => x/t) (Icc p.lead.B p.lead.X) :=
      continuousOn_id.div_const t
    have hm : MapsTo (fun x : ℝ => x/t) (Icc p.lead.B p.lead.X) (Ici 1) :=
      fun x hx => ((one_lt_div ht).mpr (hu x hx)).le
    have h₁ := e.cA.comp hi hm
    have h₂ := e.cf.comp hi hm
    have h₃ := he.2.2.1.continuousOn.comp hi hm
    have h₄ := e.cP.comp hi hm
    exact (h₁.mul (((continuousOn_const.sub h₂).sub h₃).add h₄)).div continuousOn_id
      (fun x hx => (ht.trans (hu x hx)).ne')
  have hd (x : ℝ) (hx : x ∈ Ioo p.lead.B p.lead.X) : HasDerivAt p.lead.g (G x) x := by
    have hx' := hu x (Ioo_subset_Icc_self hx)
    have h := (e.dg ((one_lt_div ht).mpr hx')).comp x ((hasDerivAt_id' x).div_const t)
    rw [p.coeff]
    refine h.congr_deriv ?_
    have hp := ht.trans hx'
    dsimp only [G,t]
    field_simp
  have hh := p.lead.log_trace ht hc ⟨G,hG,hd⟩ hp
  rw [p.coeff,p.first,p.last] at hh
  exact hh

end Piece
end HawkingRadiation.Uniform.Trace
