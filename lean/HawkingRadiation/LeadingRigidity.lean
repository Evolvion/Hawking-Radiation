import HawkingRadiation.LeadingGain

/-! # Equality of the leading Planck power forces convergence at every heat time -/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat

variable {D : ℕ → ℝ → ℝ}

theorem heat_rigidity (hp : ∀ n k, 0 < k → 0 ≤ D n k) (hi : ∀ n, FinitePower (D n))
    (hf : ∀ u, 0 < u → Lower (fun n => diagonal (D n) u) (free u))
    (he : Tendsto (fun n => luminosity (D n)) atTop (𝓝 1)) :
    ∀ u, 0 < u → Tendsto (fun n => diagonal (D n) u) atTop (𝓝 (free u)) := by
  intro u hu
  refine tendsto_order.mpr ⟨hf u hu,?_⟩
  intro y hy
  let ε := (y-free u)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr hy)
  have hc := free_continuous.continuousAt (Ioi_mem_nhds hu)
  have ht : ∀ᶠ l in 𝓝[<] u, 0 < l ∧ free l < y-ε :=
    ((eventually_gt_nhds hu).and (hc.tendsto.eventually_lt_const
      (show free u < y-ε by unfold ε; linarith))).filter_mono nhdsWithin_le_nhds
  obtain ⟨l,⟨hl,hl'⟩,hr⟩ := (ht.and (show ∀ᶠ l in 𝓝[<] u, l < u from self_mem_nhdsWithin)).exists
  obtain ⟨C,hC,h⟩ := strict_heat_comparison hε hl hr
  obtain ⟨m,hm⟩ := (reference_limit.eventually_const_lt (show 1-C < 1 by linarith)).exists
  have hm' : 1 < luminosity (reference m) + C := sub_lt_iff_lt_add.mp hm
  filter_upwards [reference_order hp hi hf m,he.eventually_lt_const hm'] with n hn hn'
  by_contra! hny
  apply hn'.not_ge (h (hi n) (reference_integrable m) hn ?_)
  intro s hs
  have hs' := hl.trans hs.1
  have h₀ := (reference_below m hs').trans (free_anti hl hs.1.le)
  exact (add_le_of_le_sub_right (h₀.trans hl'.le)).trans
    (hny.trans (diagonal_anti (hp n) (hi n) hs' hs.2))

end HawkingRadiation.Leading
