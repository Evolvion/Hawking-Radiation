import HawkingRadiation.MatchedWave

/-! # Comparison of the physical spectrum with a wall beyond the matter -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Matched

open Transfer Throat ReferenceWave HawkingRadiation.Uniform

variable {e : Exterior} {α β b t δ μ k D N : ℝ}

namespace Profile

variable (h : Profile e α β b δ μ) (hs : e.τ = 4*π*t)
include h hs

theorem problems {D : ℝ → ℝ} (hD : PhysicalSpectrum (thermal e t) t D) :
    ∃ N : ℝ → ℝ, AEStronglyMeasurable N (volume.restrict (Ioi 0)) ∧
      ∀ k, 0 < k → Nonempty (Row e t b k (D k) (N k)) ∧
        Nonempty (WallSolution (t*μ) (t*cut b) k (N k)) := by
  have ht := h.time hs
  have h₀ : t < t*12 := lt_mul_of_one_lt_right ht (by norm_num)
  have hm := (mul_pos ht h.mass_pos).le
  obtain ⟨N,hn⟩ := Weyl.has_spectrum (Schwarzschild.speed hm) (h.outside hs)
  obtain ⟨_,hg⟩ := Weyl.has_spectrum (thermal_speed e ht) (h.inside hs)
  obtain ⟨_,hx⟩ := Weyl.has_spectrum (thermal_speed e ht) h₀
  refine ⟨N,hn.measurable,?_⟩
  intro k hk
  obtain ⟨P,Q,ho,hi,_,_,_⟩ := hD k hk
  obtain ⟨Z,hz,he⟩ := hn.waves k hk
  obtain ⟨w,hw⟩ := hg.reflect_wave k
  obtain ⟨u,hu⟩ := hx.reflect_wave k
  obtain ⟨v,hv⟩ := hn.reflect_wave k
  have heq := wall_eq ht.le hm (h.inside hs) (h.outside hs)
    (fun _ hr => h.exact_tail hs hr) hw hv ho hz
  let c : AtCut e t k (D k) (P.N (t*12)) :=
    ⟨P,Q,u,ho,hi,hu,(hD.eq_wave hg.speed ht hk ho hi h₀).symm,rfl⟩
  exact ⟨⟨_,c,w,hw,(hD.eq_wave hg.speed ht hk ho hi (h.inside hs)).symm,
    heq.trans he.symm⟩,⟨v,Z,hv,hz,he.symm⟩⟩

theorem density_mem (hk : 0 < k) (v : WallSolution (t*μ) (t*cut b) k N) :
    N ∈ Ioc (0:ℝ) 2 := by
  have hm := (mul_pos (h.time hs) h.mass_pos).le
  rw [← v.density]
  exact ⟨v.outgoing.N_pos hm hk (h.outside hs),
    Schwarzschild.density_le_two v.reflecting v.outgoing hm (h.outside hs) (h.gap hs) hk⟩

theorem density_estimate (hk : 0 < k) (ha : t*cut b ≤ 1)
    (v : WallSolution (t*μ) (t*cut b) k N) :
    |N-1| ≤ 2*cut b*Outer.first k*t := by
  have hn := h.density_mem hs hk v
  have hg : Outer.Cut v.w (t*cut b) := ⟨hk,(mul_pos (h.time hs) h.mass_pos).le,
    h.outside hs,h.gap hs,v.reflecting⟩
  have he := hg.linear v.outgoing ha
  rw [v.density] at he
  have hh := mul_le_mul hn.2 he (abs_nonneg _) (by norm_num)
  have hp := hn.1
  rw [show N-1 = -(N*(N⁻¹-1)) by field_simp; ring,abs_neg,abs_mul,abs_of_pos hp]
  exact hh.trans_eq (by ring)

end Profile

end HawkingRadiation.Matched
