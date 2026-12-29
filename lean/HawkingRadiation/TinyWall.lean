import HawkingRadiation.ScatteringDyadic

/-!
# Slowly shrinking reflecting walls

The diagonal extraction first makes the truncated square on each fixed
dyad converge. Summability and a second extraction give a moving wall
for which the entire inner tail of untruncated squares is small.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer

def dyad (j : ℕ) : ℝ := 1/2^j

theorem dyad_pos (j : ℕ) : 0 < dyad j := by unfold dyad; positivity

theorem dyad_anti : Antitone dyad :=
  fun _ _ h => one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) h)

theorem dyad_limit : Tendsto dyad atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))

theorem dyad_start (j : ℕ) : dyad (j+1) = start j := rfl

theorem start_half (j : ℕ) : start j = dyad j / 2 := by
  rw [start,dyad,pow_succ]
  ring

def innerSquares (g : ℝ → ℝ) (d J : ℕ) :=
  ∑ j ∈ Finset.Ioc d J, Transfer.length g (start j)^2

/-- t is the thermal horizon radius. The wall is at dyad (J n).
The `tail` condition uses the untruncated optical lengths themselves. -/
structure TinyWall (e : ℕ → Exterior) (t : ℕ → ℝ) (J : ℕ → ℕ) : Prop where
  positive : ∀ n, 0 < t n
  outside : ∀ n, t n < start (J n)
  large : Tendsto J atTop atTop
  separation : Tendsto (fun n => t n/dyad (J n)) atTop (𝓝 0)
  tail : ∀ ε > 0, ∀ᶠ d in atTop, ∀ᶠ n in atTop,
    innerSquares (thermal (e n) (t n)) d (J n) < ε

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {J : ℕ → ℕ} {K : ℝ}

namespace TinyWall

theorem radius (h : TinyWall e t J) : Tendsto (fun n => dyad (J n)) atTop (𝓝 0) :=
  dyad_limit.comp h.large

theorem inside (h : TinyWall e t J) (n : ℕ) : t n < dyad (J n) :=
  (h.outside n).trans_le (dyad_anti (Nat.le_succ (J n)))

theorem subseq (h : TinyWall e t J) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TinyWall (e ∘ φ) (t ∘ φ) (J ∘ φ) :=
  ⟨fun n => h.positive (φ n), fun n => h.outside (φ n), h.large.comp hφ,
    h.separation.comp hφ, fun ε hε => (h.tail ε hε).mono fun _ hd => hφ.eventually hd⟩

private def truncated (e : Exterior) (t : ℝ) (j : ℕ) :=
  if 2 ≤ j then min 1 (Transfer.length (thermal e t) (start j)^2) else 0

private theorem truncated_mem (e : Exterior) (t : ℝ) (j : ℕ) :
    truncated e t j ∈ Icc (0:ℝ) 1 := by
  unfold truncated
  split
  · exact ⟨le_min zero_le_one (sq_nonneg _), min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

private theorem extract (ht : Tendsto t atTop (𝓝 0))
    (hK : ∀ᶠ n in atTop, ∀ s : Finset ℕ, Fits (t n) 1 s →
      ∑ j ∈ s, min 1 (Transfer.length (thermal (e n) (t n)) (start j)^2) ≤ K) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → ℝ), StrictMono φ ∧ Summable u ∧
      ∀ j, Tendsto (fun n => truncated (e (φ n)) (t (φ n)) j) atTop (𝓝 (u j)) := by
  let row : ℕ → ℕ → Icc (0:ℝ) 1 := fun n j => ⟨_,truncated_mem (e n) (t n) j⟩
  obtain ⟨a,φ,hφ,ha⟩ := CompactSpace.tendsto_subseq row
  let u := fun j => (a j).val
  have hu (j : ℕ) : Tendsto (fun n => truncated (e (φ n)) (t (φ n)) j)
      atTop (𝓝 (u j)) := tendsto_subtype_rng.mp (tendsto_pi_nhds.mp ha j)
  refine ⟨φ,u,hφ,summable_of_sum_le (c := K) (fun j => (a j).property.1) ?_,hu⟩
  intro s
  apply le_of_tendsto (tendsto_finsetSum s (fun j _ => hu j))
  have hs : ∀ᶠ n in atTop, ∀ j ∈ s, t n < start j :=
    (eventually_all_finset s).mpr (fun j _ =>
      ht.eventually_lt_const (show 0 < start j by unfold start; positivity))
  filter_upwards [hφ.tendsto_atTop.eventually hs,hφ.tendsto_atTop.eventually hK] with n hn hn'
  unfold truncated
  rw [← Finset.sum_filter]
  apply hn'
  intro j hj
  obtain ⟨hj,hj'⟩ := Finset.mem_filter.mp hj
  refine ⟨hn _ hj,?_⟩
  have h : 8 ≤ (2:ℝ)^(j+1) := by
    simpa [show (2:ℝ)^3 = 8 by norm_num] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 3 ≤ j+1 by omega)
  rw [start,← mul_div_assoc, mul_one,div_le_iff₀ (by positivity),one_mul]
  exact h

private theorem no_truncation (e : Exterior) (t : ℝ) {d j : ℕ} (hd : 1 ≤ d)
    (hh : (∑ i ∈ Finset.Ioc d j, truncated e t i) < 1) :
    innerSquares (thermal e t) d j = ∑ i ∈ Finset.Ioc d j, truncated e t i := by
  refine Finset.sum_congr rfl ?_
  intro i hi
  have hn := (Finset.single_le_sum (f := truncated e t)
    (fun l _ => (truncated_mem e t l).1) hi).trans_lt hh
  have hd' := (Finset.mem_Ioc.mp hi).1
  unfold truncated at hn ⊢
  rw [ite_eq_left (show 2 ≤ i by omega)] at hn ⊢
  exact (min_eq_right ((min_lt_iff.mp hn).resolve_left (lt_irrefl _)).le).symm

/-- Selection from a uniform bound on the admissible finite dyad sums.
The extracted indices advance slowly enough to permit an exact wall
schedule J n = n, simplifying subsequent compactness arguments. -/
theorem select (ht : Tendsto t atTop (𝓝 0)) (hp : ∀ n, 0 < t n)
    (hK : ∀ᶠ n in atTop, ∀ s : Finset ℕ, Fits (t n) 1 s →
      ∑ j ∈ s, min 1 (Transfer.length (thermal (e n) (t n)) (start j)^2) ≤ K) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ TinyWall (e ∘ φ) (t ∘ φ) id := by
  obtain ⟨ψ,u,hψ,hu,hlim⟩ := extract ht hK
  let δ := fun n : ℕ => 1/(n+1:ℝ)
  have hδ (n : ℕ) : 0 < δ n := by unfold δ; positivity
  have hδ' : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let v := fun i j => truncated (e (ψ i)) (t (ψ i)) j
  have he (n : ℕ) : ∀ᶠ i in atTop, t (ψ i) < start n ∧ t (ψ i)/dyad n < δ n ∧
      (∑ j ∈ Finset.range (n+1), |v i j-u j|) < δ n := by
    have ht' := ht.comp hψ.tendsto_atTop
    have ht'' : Tendsto (fun i => t (ψ i)/dyad n) atTop (𝓝 0) := by
      simpa only [zero_div,Function.comp_def] using ht'.div_const (dyad n)
    have h₁ (j : ℕ) : Tendsto (fun i => |v i j-u j|) atTop (𝓝 0) := by
      simpa only [sub_self,abs_zero] using ((hlim j).sub_const (u j)).abs
    have h₂ := tendsto_finsetSum (Finset.range (n+1)) (fun j _ => h₁ j)
    simp only [Finset.sum_const_zero] at h₂
    exact (ht'.eventually_lt_const (dyad_pos (n+1))).and
      ((ht''.eventually_lt_const (hδ n)).and (h₂.eventually_lt_const (hδ n)))
  obtain ⟨φ,hφ,h⟩ := extraction_forall_of_eventually he
  refine ⟨ψ ∘ φ,hψ.comp hφ,fun _ => hp _,fun n => (h n).1,tendsto_id,?_,?_⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hδ'
      (fun n => div_nonneg (hp _).le (dyad_pos _).le) (fun n => (h n).2.1.le)
  intro ε hε
  let η := min ε 1 / 2
  have hη : 0 < η := half_pos (lt_min hε zero_lt_one)
  obtain ⟨s,hs⟩ := summable_iff_vanishing.mp hu (Iio η) (Iio_mem_nhds hη)
  filter_upwards [eventually_ge_atTop (s.sup id),eventually_ge_atTop 1] with d hd hd'
  filter_upwards [hδ'.eventually_lt_const hη] with n hn
  have h₁ : (∑ j ∈ Finset.Ioc d n, u j) < η := hs _ (Finset.disjoint_left.mpr
    (fun {j} hj hjs => (Finset.mem_Ioc.mp hj).1.not_ge ((Finset.le_sup hjs).trans hd)))
  have h₂ : (∑ j ∈ Finset.Ioc d n, (v (φ n) j-u j)) < η := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => le_abs_self _))
    apply lt_of_le_of_lt _ ((h n).2.2.trans hn)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hj).2))
      (fun _ _ _ => abs_nonneg _)
  rw [Finset.sum_sub_distrib] at h₂
  have hh : (∑ j ∈ Finset.Ioc d n, v (φ n) j) < min ε 1 := by unfold η at *; linarith
  simp only [Function.comp_def,id_eq]
  rw [no_truncation _ _ hd' (lt_min_iff.mp hh).2]
  exact (lt_min_iff.mp hh).1

end TinyWall
end HawkingRadiation
