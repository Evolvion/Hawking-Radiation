import HawkingRadiation.MatchedTransportBounds

/-! # Transport of the static incoming row through a general matter region -/

open Filter MeasureTheory Real Set
noncomputable section

namespace HawkingRadiation.Matched
open Transfer

def transportError (β b : ℝ) : ℝ := 4*(1+|cut b/β|)*(cut b)^2/β^2

theorem transportError_nonneg (β b : ℝ) : 0 ≤ transportError β b := by
  unfold transportError
  positivity

namespace Transport

theorem normSq_shift {e : Exterior} {t k : ℝ} (Q : Solution (thermal e t) k (Ioi t)) (r : ℝ) :
    Complex.normSq (shiftedAt Q r) = shifted Q.re r ^ 2 + shifted Q.im r ^ 2 := by
  simp [Complex.normSq_apply,shiftedAt,Solution.field,Solution.velocity,shifted,sq]

end Transport

namespace Row

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

theorem transfer (w : Row e t b k D N) (h : Profile e α β b δ μ)
    (hs : e.τ = 4*π*t) (hk : 0 < k) (hc : k*t ≤ 1) :
    |Complex.normSq (shiftedAt w.core.Q (cut b)) - Complex.normSq w.core.target| ≤
      transportError β b*k^2*t^2 := by
  have ht := h.time hs
  have hq (r : ℝ) (hr : 12 ≤ r) :=
    w.core.incoming.contracts ht (lt_mul_of_one_lt_right ht (show 1 < r by linarith))
  have hu (r : ℝ) (hr : 12 ≤ r) : w.core.Q.re.energy (t*r) ≤ 1 := by
    simpa [Wave.energy,dot,Solution.field,Solution.velocity] using hq r hr 1 0
  have hv (r : ℝ) (hr : 12 ≤ r) : w.core.Q.im.energy (t*r) ≤ 1 := by
    simpa [Wave.energy,dot,Solution.field,Solution.velocity] using hq r hr 0 1
  have hr := Transport.square_change w.core.Q.re h hs hk hu hc
  have hi := Transport.square_change w.core.Q.im h hs hk hv hc
  rw [← w.shift_twelve,Transport.normSq_shift,Transport.normSq_shift,add_sub_add_comm]
  refine (abs_add_le _ _).trans ((add_le_add hr hi).trans_eq ?_)
  unfold transportError
  ring

end Row
end HawkingRadiation.Matched
