import HawkingRadiation.TracePiece

/-! # Control of the loss on a nested radial interval -/

open Set Filter Real MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Uniform.Trace
open Transfer

namespace Piece
variable {e : Exterior} {a b c d δ : ℝ}

theorem split_cost (p : Piece e a c) (l : Piece e a b) (r : Piece e b c)
    (he : e.regularOutside) : p.cost = l.cost + r.cost := by
  have hi := density_integrable e
  have hh (x : ℝ) (hx : horizonScale e < x) :=
    hi.mono_set (Ioi_subset_Ioi hx.le)
  have hc := p.start.trans_le p.order
  have hu := intervalIntegral.integral_interval_add_Ioi (hh a p.start) (hh b r.start)
  have hv := intervalIntegral.integral_interval_add_Ioi (hh b r.start) (hh c hc)
  have hw := intervalIntegral.integral_interval_add_Ioi (hh a p.start) (hh c hc)
  rw [intervalIntegral.integral_of_le l.order] at hu
  rw [intervalIntegral.integral_of_le r.order] at hv
  rw [intervalIntegral.integral_of_le p.order] at hw
  rw [p.exact_cost he,l.exact_cost he,r.exact_cost he,← mul_add]
  exact congrArg (fun z : ℝ => π/2*z) (by linarith only [hu,hv,hw])

theorem triangle (p : Piece e a c) (l : Piece e a b) (r : Piece e b c) (k : ℝ) :
    √(l.loss k) ≤ √(p.loss k) + √(r.loss k) ∧
    √(r.loss k) ≤ √(p.loss k) + √(l.loss k) :=
  p.lead.log_triangle l.lead r.lead (p.first.trans l.first.symm) (l.last.trans r.first.symm)
    (r.last.trans p.last.symm) (p.coeff.trans l.coeff.symm) (p.coeff.trans r.coeff.symm) k

/-- Extending both ends introduces a cost bounded by the two added integrals. -/
theorem nested (p : Piece e b c) (q : Piece e a d) (he : e.regularOutside)
    (hab : a ≤ b) (hcd : c ≤ d) (hd : 0 < δ) :
    (1-2*δ)*p.cost ≤ (∫ k in Ioi 0, min (p.loss k) (q.loss k)) +
      (1/δ)*(q.cost-p.cost) := by
  let l := piece q.start hab
  let r := piece (p.start.trans_le p.order) hcd
  let m := piece p.start (p.order.trans hcd)
  have hi := p.loss_integrable
  have hj := q.loss_integrable
  have hu := l.loss_integrable
  have hv := r.loss_integrable
  have hc : q.cost-p.cost = l.cost + r.cost := by
    rw [q.split_cost l m he,m.split_cost p r he]
    ring
  rw [hc,cost,cost,cost,← integral_add hu hv,← integral_const_mul,← integral_const_mul]
  erw [← integral_add (hi.inf hj) ((hu.add hv).const_mul (1/δ))]
  refine integral_mono (hi.const_mul _) ((hi.inf hj).add ((hu.add hv).const_mul _)) ?_
  intro k
  refine cut_estimate (p.loss_nonneg k) (q.loss_nonneg k) (l.loss_nonneg k)
    (r.loss_nonneg k) ?_ hd
  exact (m.triangle p r k).1.trans (add_le_add_left (q.triangle l m k).2 _)

end Piece

end HawkingRadiation.Uniform.Trace
