import HawkingRadiation.Barrier
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # The mass–lapse inequality at zero temperature

There are two distinct limits. Temperature goes to zero at fixed radii
first. Only then do the inner and outer radii tend to one and infinity.
The auxiliary filter below makes this order explicit.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Support

variable {ι : Type*} {φ : Filter ι} {e : ι → Exterior} {A μ l : ℝ}

/-- Convergence data at the two ends of a cold exterior.
No convergence of the horizon lapse or of the ADM mass is required. -/
structure ColdLimit (e : ι → Exterior) (φ : Filter ι) (A μ : ℝ) : Prop where
  temperature : Tendsto (fun i => (e i).τ) φ (𝓝 0)
  positive : 0 < A
  inner : ∃ h : ι → ℝ, (∀ᶠ i in φ, 1 < h i) ∧ Tendsto h φ (𝓝 1) ∧
    Tendsto (fun i => (e i).A (h i)) φ (𝓝 A)
  outer : ∃ R : ι → ℝ, Tendsto R φ atTop ∧ Tendsto (fun i => (e i).Mg (R i)) φ (𝓝 μ)

/-- The optimal trial charge at the inner boundary tends to one, even
if the actual pressure has no limit. -/
theorem charge_at_inner {h : ι → ℝ} (ht : Tendsto (fun i => (e i).τ) φ (𝓝 0))
    (hA : 0 < A) (hh : ∀ᶠ i in φ, 1 < h i) (hh' : Tendsto h φ (𝓝 1))
    (ha : Tendsto (fun i => (e i).A (h i)) φ (𝓝 A)) :
    Tendsto (fun i => (e i).f (h i)) φ (𝓝 0) ∧
    Tendsto (fun i => (e i).Z (h i)) φ (𝓝 1) := by
  have hf : Tendsto (fun i => (e i).f (h i)) φ (𝓝 0) := by
    have hu : Tendsto (fun i => 1 - 1 / h i) φ (𝓝 0) := by
      simpa using (hh'.inv₀ one_ne_zero).const_sub 1
    exact tendsto_const_nhds.squeeze' hu
      (hh.mono fun i hi => ((e i).f_pos hi).le)
      (hh.mono fun i hi => (e i).f_upper hi.le)
  have hc : Tendsto (fun i => (e i).cap (h i)) φ (𝓝 1) := by
    simpa [Exterior.cap, Exterior.u] using (hh'.mul (hf.sqrt.const_sub 1)).pow 2
  let q := fun i => 1 - ((e i).τ + 7 * (h i - 1)) / (e i).A (h i)
  have hq : Tendsto q φ (𝓝 1) := by
    have h₁ := (ht.add ((hh'.sub_const 1).const_mul 7)).div ha hA.ne'
    simpa [q, Pi.div_def] using h₁.const_sub 1
  have hw : Tendsto (fun i => min ((e i).cap (h i)) (h i ^ 2 * q i)) φ (𝓝 1) := by
    simpa using hc.min ((hh'.pow 2).mul hq)
  refine ⟨hf, hw.squeeze' hc ?_ (Eventually.of_forall fun _ => min_le_left _ _)⟩
  filter_upwards [hh] with i hi
  have hle : q i ≤ (e i).Q (h i) := by
    rw [show q i = _ from rfl, sub_le_comm, le_div_iff₀ ((e i).A_pos hi.le), mul_comm]
    exact (e i).pressure_estimate hi.le
  exact min_le_min le_rfl ((mul_le_mul_of_nonneg_left hle (sq_nonneg _)).trans (le_max_right _ _))

theorem ColdLimit.mass_ge_one [φ.NeBot] (h : ColdLimit e φ A μ) : 1 ≤ μ := by
  obtain ⟨R,hR,hm⟩ := h.outer
  apply ge_of_tendsto hm
  filter_upwards [hR.eventually (eventually_ge_atTop 1)] with i hi
  exact ((e i).mass_ge_one hi).trans ((e i).M_le_Mg hi)

theorem ColdLimit.lapse_le_one [φ.NeBot] (h : ColdLimit e φ A μ) : A ≤ 1 := by
  obtain ⟨_,hh,_,ha⟩ := h.inner
  exact le_of_tendsto ha (hh.mono fun i hi => (e i).lapse_le_one hi.le)

theorem ColdLimit.log_support [φ.NeBot] (h : ColdLimit e φ A μ)
    (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    log 2 + l * log A - K l (1/4) ≤ log μ := by
  obtain ⟨a, ha, ha', hA⟩ := h.inner
  obtain ⟨b, hb, hM⟩ := h.outer
  obtain ⟨hf, hZ⟩ := charge_at_inner h.temperature h.positive ha ha' hA
  have hL : Tendsto (fun i => (e i).L (a i) ((e i).Z (a i))) φ (𝓝 2) := by
    have h' := (ha'.mul (hf.const_sub 1)).add (hZ.div ha' one_ne_zero)
    norm_num [Exterior.L, Exterior.M, Pi.div_def] at h' ⊢
    exact h'
  have hc : Tendsto (fun i => (e i).c (a i) ((e i).Z (a i))) φ (𝓝 (1/4)) := by
    have h' := hZ.div (hL.pow 2) (by norm_num)
    norm_num at h'
    exact h'
  have hK := (hasDerivAt_K hl (show (1/4 : ℝ) ∈ Icc 0 (1/4) by norm_num)).continuousAt.tendsto
  have hI := ((hL.log (by norm_num)).add ((hA.log h.positive.ne').const_mul l)).sub
    (hK.comp hc)
  have hO := (hM.add ((hM.pow 2).div_atTop hb)).log
    (show μ + 0 ≠ 0 by linarith [h.mass_ge_one])
  rw [add_zero] at hO
  apply le_of_tendsto_of_tendsto hI hO
  filter_upwards [ha, ha'.eventually_lt_const (show (1:ℝ) < 2 by norm_num),
    hb.eventually (eventually_ge_atTop 2)] with i hi hi' hbi
  exact (e i).finite_support hl hi (hi'.le.trans hbi) ⟨(e i).Z_nonneg _,le_rfl⟩

/-- Proposition 2, the lower bound for each supporting slope. -/
theorem ColdLimit.mass_lapse [φ.NeBot] (h : ColdLimit e φ A μ)
    (hl : l ∈ Icc (59/100 : ℝ) (63/100)) :
    2 * exp (-K l (1/4)) ≤ μ * A ^ (-l) := by
  have hm := zero_lt_one.trans_le h.mass_ge_one
  rw [rpow_def_of_pos h.positive, ← log_le_log_iff (by positivity) (by positivity),
    log_mul (by norm_num) (exp_pos _).ne', log_mul hm.ne' (exp_pos _).ne', log_exp, log_exp]
  linarith [h.log_support hl]

/-- In a two-index limit the index of the geometry tends to infinity
inside the radius index. This filter makes no uniformity assumption in r. -/
def iterated (φ : Filter ι) : Filter (ℕ × ι) :=
  (atTop : Filter ℕ).bind (fun j => φ.map (Prod.mk j))

theorem eventually_iterated {p : ℕ × ι → Prop} :
    (∀ᶠ z in iterated φ, p z) ↔ ∀ᶠ j in atTop, ∀ᶠ i in φ, p (j,i) := by
  simp only [iterated, eventually_bind, eventually_map]

instance iterated_neBot [φ.NeBot] : (iterated φ).NeBot := by
  rw [← frequently_true_iff_neBot, Filter.Frequently, eventually_iterated]
  intro h
  obtain ⟨_, hi⟩ := h.exists
  exact hi.exists.choose_spec trivial

theorem iterated_fst : Tendsto Prod.fst (iterated φ) atTop := by
  refine tendsto_atTop.2 fun j => eventually_iterated.mpr ?_
  exact (eventually_ge_atTop j).mono fun _ hj => Eventually.of_forall fun _ => hj

theorem iterated_snd : Tendsto Prod.snd (iterated φ) φ := by
  intro s hs
  exact eventually_iterated.mpr (Eventually.of_forall fun _ => hs)

theorem iterated_tendsto {f : ℕ → ι → ℝ} {a : ℕ → ℝ} {b : ℝ}
    (hin : ∀ j, Tendsto (f j) φ (𝓝 (a j))) (hout : Tendsto a atTop (𝓝 b)) :
    Tendsto (fun z : ℕ × ι => f z.1 z.2) (iterated φ) (𝓝 b) := by
  intro s hs
  obtain ⟨t, hts, ht, hbt⟩ := mem_nhds_iff.mp hs
  apply eventually_iterated.mpr
  filter_upwards [hout.eventually (ht.mem_nhds hbt)] with j hj
  exact (hin j).eventually (mem_of_superset (ht.mem_nhds hj) hts)

/-- A formulation in exactly the order of limits used in Section VI. -/
theorem of_iterated_limits {a b L M : ℕ → ℝ}
    (ht : Tendsto (fun i => (e i).τ) φ (𝓝 0)) (hA : 0 < A)
    (ha : ∀ j, 1 < a j) (ha' : Tendsto a atTop (𝓝 1)) (hb : Tendsto b atTop atTop)
    (hi : ∀ j, Tendsto (fun i => (e i).A (a j)) φ (𝓝 (L j)))
    (ho : ∀ j, Tendsto (fun i => (e i).Mg (b j)) φ (𝓝 (M j)))
    (hi' : Tendsto L atTop (𝓝 A)) (ho' : Tendsto M atTop (𝓝 μ)) :
    ColdLimit (fun z : ℕ × ι => e z.2) (iterated φ) A μ where
  temperature := ht.comp iterated_snd
  positive := hA
  inner := ⟨a ∘ Prod.fst, Eventually.of_forall (fun z => ha z.1), ha'.comp iterated_fst,
    iterated_tendsto hi hi'⟩
  outer := ⟨b ∘ Prod.fst, hb.comp iterated_fst, iterated_tendsto ho ho'⟩

end HawkingRadiation
