import HawkingRadiation.FreedomCoreLimits

/-!
# Realization of all horizon pairs with minimal limiting mass

Every sequence here is indexed by the exact virtual reference temperature.
The radius, joining surface and physical temperature have simultaneous
cubic error bounds in that temperature. The exteriors are exactly vacuum
for r ≥ 7.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

private theorem sequence {g : ℝ → ℝ}
    (hg : ∀ᶠ x in 𝓝[>] (0:ℝ), g x ∈ Icc (x+32*x^3) 1) :
    ∃ (u δ ε R : ℕ → ℝ), Tendsto u atTop (𝓝[>] 0) ∧ Tendsto δ atTop (𝓝[>] 0) ∧
      ∀ n, Fit (δ n) (g (δ n)) (ε n) (R n) ∧ 0 < u n ∧ (reference (u n)).τ = u n ∧
        Layer.parameter lStar_mem (u n) = δ n ∧ δ n * coreA (δ n) = u n ∧
        AStar/2 ≤ coreA (δ n) := by
  have hd := Layer.parameter_tendsto lStar_mem
  have hu : ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u ∧ (reference u).τ = u ∧
      let δ := Layer.parameter lStar_mem u
      δ ∈ Ioc (0:ℝ) (1/100) ∧ g δ ∈ Icc (δ+32*δ^3) 1 ∧ δ * coreA δ = u ∧
        AStar/2 ≤ coreA δ := by
    filter_upwards [self_mem_nhdsWithin,reference_temperature,Layer.parameter_spec lStar_mem,
      hd.eventually (Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/100)),hd.eventually hg,
      (coreA_limit.comp hd).eventually_const_lt (half_lt_self AStar_pos)] with u hp ht hδ hr hs ha
    refine ⟨hp,ht,hr,hs,?_,ha.le⟩
    have he := hδ.2
    rw [Layer.family_eq lStar_mem hδ.1,Layer.exterior_temperature] at he
    exact he
  obtain ⟨v,hv⟩ := exists_seq_tendsto (α := ℝ) (𝓝[>] (0:ℝ))
  obtain ⟨i,hi⟩ := eventually_atTop.mp (hv.eventually hu)
  let u (n : ℕ) := v (n+i)
  let δ (n : ℕ) := Layer.parameter lStar_mem (u n)
  have he (n : ℕ) := hi (n+i) (Nat.le_add_left _ _)
  have hs (n : ℕ) : ∃ ε, LayerData (δ n) (g (δ n)) ε ∧ gap (δ n) (g (δ n)) ε = 0 :=
    find_temperature (he n).2.2.1 (he n).2.2.2.1
  choose ε hε using hs
  have ht : Tendsto u atTop (𝓝[>] 0) := hv.comp (tendsto_add_atTop_nat i)
  refine ⟨u,δ,ε,fun n => radius (δ n) (g (δ n)) (ε n),ht,hd.comp ht,?_⟩
  intro n
  exact ⟨⟨(hε n).1,(hε n).2,rfl⟩,(he n).1,(he n).2.1,rfl,(he n).2.2.2.2⟩

theorem realize {a d : ℝ} (h : (a,d) ∈ horizonPairs) :
    ∃ (e : ℕ → Exterior) (u R b m : ℕ → ℝ) (K : ℝ),
      (∀ n, Match (e n) (u n) (R n) (b n)) ∧ Tendsto u atTop (𝓝[>] 0) ∧
      (∀ n, |R n-1|+|b n-1|+|(e n).τ-u n| ≤ K*(u n)^3) ∧
      Tendsto (fun n => (e n).A 1) atTop (𝓝 a) ∧
      Tendsto (fun n => (e n).E 1) atTop (𝓝 d) ∧
      (∀ n r, 7 ≤ r → (e n).M r = m n ∧ (e n).A r = 1 ∧
        (e n).E r = 0 ∧ (e n).P r = 0 ∧ (e n).S r = 0) ∧ Tendsto m atTop (𝓝 muStar) := by
  obtain ⟨g,G,hG,hg,hg',hg''⟩ := choose_lapse h
  obtain ⟨u,δ,ε,R,hu,hδ,hs⟩ := sequence hg''
  have hf (n : ℕ) := (hs n).1
  let e (n : ℕ) := (hf n).exterior
  let m (n : ℕ) := R n * Layer.B lStar (δ n) 1
  have ht := (tendsto_nhdsWithin_iff.mp hδ).1
  refine ⟨e,u,R,join ∘ δ,m,103/(AStar/2)^3,?_,hu,?_,?_,?_,?_,?_⟩
  · intro n
    exact (hf n).matching (hs n).2.1 (hs n).2.2.1 (hs n).2.2.2.1
  · intro n
    exact error (hf n) (hs n).2.2.2.2.1 (hs n).2.2.2.2.2
  · have hh := (hg.comp hδ).mul (coreA_limit.comp hδ)
    rw [hG] at hh
    exact hh.congr' (.of_forall fun n => (hf n).horizon.1.symm)
  · have he : Tendsto (fun n => ε n / g (δ n)) atTop (𝓝 (1-2*d)) := by
      have hh := hg'.comp hδ
      have hz := (ht.pow 2).const_mul 32
      norm_num only [zero_pow,mul_zero] at hz
      have hlo := hh.sub hz
      have hhi := hh.add hz
      rw [sub_zero] at hlo
      rw [add_zero] at hhi
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi ?_ ?_
      · intro n
        dsimp only [Pi.sub_apply,Function.comp_apply]
        linarith only [(abs_le.mp (ratio_error (hf n).toLayerData)).1]
      · intro n
        dsimp only [Pi.add_apply,Function.comp_apply]
        linarith only [(abs_le.mp (ratio_error (hf n).toLayerData)).2]
    have hh := (he.const_sub 1).div_const 2
    rw [show (1-(1-2*d))/2 = d by ring] at hh
    exact hh.congr' (.of_forall fun n => (hf n).horizon.2.1.symm)
  · exact fun n _ hr => (hf n).vacuum hr
  · have hR : Tendsto R atTop (𝓝 1) := by
      have hlo := ((ht.pow 3).const_mul 70).const_sub 1
      have hhi := (ht.pow 3).const_add 1
      norm_num only [zero_pow,mul_zero,sub_zero,add_zero] at hlo hhi
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi
        (fun n => (hf n).lower) (fun n => (hf n).before.le)
    have hh := hR.mul (mass_limit.comp hδ)
    rw [one_mul] at hh
    exact hh

end HawkingRadiation.Freedom
