import HawkingRadiation.SlabWalk
import HawkingRadiation.HeatLeadOrder

/-!
# A quantitative heat test on the half line

For every finite interval we construct two continuous paths, joining
the baseline, slowed slab and true inverse speeds. Complete monotonicity
on the second path transports the strict finite-slab bound to the endpoints.
Only the two original endpoint resolvents need a spectral representation.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {a b B θ x : ℝ} {v w K R f : ℝ → ℝ}

def slow (hB : 0 < B) : Step := ⟨low B/2, half_pos (low_pos hB)⟩

def spread (hB : 0 < B) : Step :=
  ⟨high B - low B, sub_pos.mpr (by
    unfold high low
    apply pow_lt_pow_left₀ _ (by positivity) (by decide)
    field_simp
    norm_num)⟩

/-- Conditions on the inverse speeds. The upper bound is only imposed on
the trial speed. The true medium may have additional slow regions. -/
structure SlowSlab (a B θ : ℝ) (v w : ℝ → ℝ) : Prop where
  left : 0 < a
  order : a ≤ B / 2
  nonneg : 0 ≤ θ
  base : ContinuousOn v (Ici a)
  actual : ContinuousOn w (Ici a)
  lower : ∀ r ∈ Ici a, 1 ≤ v r
  upper : ∀ r ∈ Ici a, v r + changeSpeed B θ r ≤ 3
  bound : ∀ r ∈ Ici a, v r + changeSpeed B θ r ≤ w r

theorem SlowSlab.le (s : SlowSlab a B θ v w) (r : ℝ) (hr : r ∈ Ici a) : v r ≤ w r :=
  (le_add_of_nonneg_right (mul_nonneg s.nonneg (bump_bounds B r).1)).trans (s.bound r hr)

theorem SlowSlab.finite (s : SlowSlab a B θ v w) (hB : 0 < B) (hb : 8*B ≤ b) :
    ∃ U Q V P : ℝ → ℝ → ℝ, Family a b v U Q ∧ Family a b w V P ∧
      ∀ n : ℕ, n*(θ * amount B / 2) ≤
        walk (slow hB) (spread hB) n n 0 (fun y => V a y - U a y) (low B/2) := by
  have ha := s.order
  have hab : a ≤ b := by linarith
  have ht : ContinuousOn (changeSpeed B θ) (Icc a b) := by unfold changeSpeed bump; fun_prop
  have hv : ContinuousOn v (Icc a b) := s.base.mono Icc_subset_Ici_self
  have hs (r : ℝ) (hr : r ∈ Icc a b) : 0 ≤ v r := zero_le_one.trans (s.lower r hr.1)
  have hc (r : ℝ) : 0 ≤ changeSpeed B θ r := mul_nonneg s.nonneg (bump_bounds B r).1
  obtain ⟨U,Q,hU⟩ := exists_path s.left hab hv ht hs (fun r _ => hc r)
  obtain ⟨V,P,hV⟩ := exists_path s.left hab (hv.add ht)
    ((s.actual.mono Icc_subset_Ici_self).sub (hv.add ht)) (fun r hr => add_nonneg (hs r hr) (hc r))
    (fun r hr => sub_nonneg.mpr (s.bound r hr.1))
  have h₀ : Family a b v (U 0) (Q 0) := by
    have h := hU.solutions 0 ⟨le_rfl, zero_le_one⟩; unfold blend at h; simpa using h
  have h₁ : Family a b (fun r => v r + changeSpeed B θ r) (U 1) (Q 1) := by
    have h := hU.solutions 1 ⟨zero_le_one, le_rfl⟩; unfold blend at h; simpa using h
  have h₂ : Family a b (fun r => v r + changeSpeed B θ r) (V 0) (P 0) := by
    have h := hV.solutions 0 ⟨le_rfl, zero_le_one⟩; unfold blend at h; simpa using h
  have h₃ : Family a b w (V 1) (P 1) := by
    have h := hV.solutions 1 ⟨zero_le_one, le_rfl⟩; unfold blend at h; simpa using h
  have he (y : ℝ) (hy : 0 < y) : V 0 a y = U 1 a y := by
    have hu := hU.solutions 1 ⟨zero_le_one, le_rfl⟩ y hy
    have hv' : Lead a b (blend v (changeSpeed B θ) 1) (fun r => V 0 r y)
        (fun r => P 0 r y) y := by unfold blend; simpa using h₂ y hy
    have hw := cross_identity ht hu hv'
    simpa [sub_eq_zero] using hw
  let F := fun y => U 1 a y - U 0 a y
  let G := fun y => V 1 a y - U 1 a y
  have hG : CM G := by
    intro l y hy
    rw [delta_congr (g := fun z => V 1 a z - V 0 a z) l hy
      (fun z hz => by rw [he z hz])]
    exact hV.order l y hy
  have hf (y : ℝ) (hy : 0 < y) := finite_test hB s.nonneg (h₀ y hy) (h₁ y hy)
    (fun r hr => s.lower r hr.1) (fun r hr => s.upper r hr.1) ha hb
  have hl := low_pos hB
  have hl' : θ * amount B * (1/2) ≤ F (low B) := (hf _ hl).1 rfl
  have hh : F (high B) ≤ θ * amount B * (1/128) := (hf _ (high_pos hB)).2.2 rfl
  have hx : F (low B/2) ≤ θ * amount B := (hf _ (half_pos hl)).2.1
  refine ⟨U 0,Q 0,V 1,P 1,h₀,h₃,?_⟩
  intro n
  have hw : win (slow hB) (spread hB) F (low B/2) = F (low B) - F (high B) := by
    simp [win,slow,spread,add_halves]
  rw [show (fun y => V 1 a y - U 0 a y) = (fun y => F y + G y) by
    ext y; unfold F G; ring, walk_add]
  have hW := walk_lower (slow hB) (spread hB) n n 0 (f := F) hU.order (half_pos hl)
  rw [hw,Nat.cast_zero] at hW
  refine le_trans ?_ (add_le_add hW
    (walk_nonneg (slow hB) (spread hB) n n 0 hG (half_pos hl)))
  have hn : (0:ℝ) ≤ n := by positivity
  linarith only [mul_le_mul_of_nonneg_left hl' hn, mul_le_mul_of_nonneg_left hh hn,
    mul_le_mul_of_nonneg_left hx hn,
    mul_nonneg hn (mul_nonneg s.nonneg (amount_pos hB).le)]

theorem SlowSlab.walk_gain (s : SlowSlab a B θ v w) (hB : 0 < B)
    (hK : Represents a v K) (hR : Represents a w R) (n : ℕ) :
    n*(θ * amount B / 2) ≤ walk (slow hB) (spread hB) n n 0
      (fun y => laplace R y - laplace K y) (low B/2) := by
  let b := fun i : ℕ => 8*B + i
  have hb : Tendsto b atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by positivity))
      tendsto_natCast_atTop_atTop
  choose U Q V P hv hw hg using fun i => s.finite hB
    (show 8*B ≤ b i by unfold b; exact le_add_of_nonneg_right (by positivity))
  apply ge_of_tendsto (walk_limit (slow hB) (spread hB) n n 0
    (F := fun i y => V i a y - U i a y) _ (half_pos (low_pos hB)))
    (Eventually.of_forall fun i => hg i n)
  intro x hx
  obtain ⟨_,_,u,he⟩ := hK x hx
  obtain ⟨_,_,u',he'⟩ := hR x hx
  rw [← he, ← he']
  exact (u'.lead_limit (U := fun i r => V i r x) (Q := fun i r => P i r x)
    hb (fun i => hw i x hx)).sub
    (u.lead_limit (U := fun i r => U i r x) (Q := fun i r => Q i r x) hb (fun i => hv i x hx))

end HawkingRadiation.Heat.Slab
