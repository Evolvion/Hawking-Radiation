import HawkingRadiation.MatchedWave

/-! # Flux bound and outgoing-wall identity at a variable matching radius -/

noncomputable section
open Set Real Filter
open scoped Topology

namespace HawkingRadiation.Matched

open Transfer Throat

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

namespace Row

variable (w : Row e t b k D N) (h : Profile e α β b δ μ) (hs : e.τ = 4*π*t)
    (hk : 0 < k) (hN : N ∈ Ioc (0:ℝ) 2)
include h hs

theorem contracts : Contractive w.z w.v := w.core.incoming.contracts (h.time hs) (h.inside hs)

theorem area : wedge w.z w.v = -(1/cut b)^2 := by
  have ht := h.time hs
  have hp := h.cut_pos
  rw [z,v,w.core.incoming.area ht (h.inside hs)]
  field_simp

theorem imag : w.M.im = (k*(t*cut b))^2*N := by
  rw [M,w.core.outgoing.M_im (h.time hs).le (h.inside hs),w.density]

theorem expansion : w.d - Complex.normSq w.z =
    2*w.M.re*(w.z.re*w.v.re+w.z.im*w.v.im) +
      Complex.normSq w.M*Complex.normSq w.v + 2*k^2*t^2*N := by
  have he := normSq_identity 1 w.M w.z w.v
  rw [one_mul,w.area h hs,show wedge 1 w.M = w.M.im by simp [wedge],w.imag h hs] at he
  rw [d,he]
  have hp := h.cut_pos
  simp only [rowNorm,Complex.normSq_apply,Complex.one_re,Complex.one_im]
  field_simp
  ring

include hN in
theorem floor : 1/(cut b)^4 ≤ w.d := by
  have hm : 0 ≤ w.M.im := by
    rw [w.imag h hs]
    exact mul_nonneg (sq_nonneg _) hN.1.le
  have he := ReferenceWave.flux_floor (w.contracts h hs).rows.2 hm (by
    rw [w.area h hs]
    exact neg_nonpos.mpr (sq_nonneg _))
  rw [w.area h hs] at he
  exact (show 1/(cut b)^4 = (-(1/cut b)^2)^2 by ring).trans_le he

include hk

theorem formula : D = N / w.d := by
  refine w.spectrum.symm.trans ?_
  rw [w.core.outgoing.wall_eq (h.time hs) hk (h.inside hs),w.density]
  rfl

include w hN

theorem power : D ∈ Ioc (0:ℝ) (2*(cut b)^4) := by
  have hp := h.cut_pos
  have hl := w.floor h hs hN
  have hd : 0 < w.d := lt_of_lt_of_le (by positivity) hl
  have hh := (div_le_iff₀ (by positivity : 0 < (cut b)^4)).mp hl
  rw [w.formula h hs hk]
  exact ⟨div_pos hN.1 hd,(div_le_iff₀ hd).mpr (by linarith only [hh,hN.2])⟩

theorem difference : D-N = D*(1-w.d) := by
  have hp := h.cut_pos
  have hd : 0 < w.d := lt_of_lt_of_le (by positivity) (w.floor h hs hN)
  linarith only [(eq_div_iff hd.ne').mp (w.formula h hs hk)]

omit hN in
theorem impedance (hc : k*(t*cut b) ≤ 1/2) :
    Complex.normSq w.M ≤ (cut b)^2*wallBound (1/2)*k^2*t^2 := by
  have ht := h.time hs
  have ha : t*cut b ≤ 1/2/k := (le_div_iff₀ hk).mpr (by linarith)
  have he := w.core.outgoing.impedance_bound w.reflect (thermal_speed e ht) hk
    (h.inside hs) ha (by norm_num : (0:ℝ) < 1/2) (fun _ hx => h.half hs hx.1)
    (mul_div_cancel₀ _ hk.ne')
  exact he.trans_eq (by ring)

end Row
end HawkingRadiation.Matched
