import HawkingRadiation.ColdWallCheckerMid

/-! # Verified frequency sweep for cold-wall comparisons -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox Transfer

variable {g : ℝ → ℝ} {a t k : ℝ} {l A c₀ c₂ j K cost n : ℕ} {slabs : List Slab}
  {bins : List Bin}

theorem mid_ok (hb : BoxData t a l A) (hj : 0 < j) (hf : Floors g a slabs)
    (hjK : j ≤ K) (hk : k ∈ Icc (val j) (val K))
    (he : mid l A c₀ c₂ j K n slabs = true) :
    Mid g t a (val c₀) (val c₂) k := by
  unfold mid at he
  split at he
  · contradiction
  rename_i u hu
  exact test_ok hb hj (run_ok (hj.trans_le hjK) (hf.take n) hu) hk he

theorem sweep_ok (hb : BoxData t a l A) (hj : 0 < j) (hf : Floors g a slabs)
    (hj' : j < 26000000) (hk : k ∈ Icc (val j) 26)
    (he : sweep l A c₀ c₂ j slabs bins = true) :
    Mid g t a (val c₀) (val c₂) k := by
  induction bins generalizing j with
  | nil =>
    rw [sweep,decide_eq_true_eq] at he
    exact (not_le_of_gt hj' he).elim
  | cons b bins ih =>
    obtain ⟨K,n⟩ := b
    simp only [sweep,Bool.and_eq_true,decide_eq_true_eq] at he
    rcases le_or_gt k (val K) with h|h
    · exact mid_ok hb hj hf he.1.1 ⟨hk.1,h⟩ he.1.2
    have hu : K < 26000000 := by
      by_contra! hK
      have hh := val_le hK
      rw [show val 26000000 = 26 by norm_num [val]] at hh
      exact (not_lt_of_ge (hk.2.trans hh)) h
    exact ih (hj.trans_le he.1.1) hu ⟨h.le,hk.2⟩ he.2

/-- Only geometric hypotheses and the integer certificate remain. -/
theorem check_ok {e : Exterior} (ht : 0 < t) (ht' : t ≤ 0.00876) (ha : t < a)
    (hq : (t/a)^2 ≤ 0.193) (hl : a ∈ Icc (val l) (val A))
    (hf : Floors (thermal e t) a slabs)
    (hcheck : check l A c₀ c₂ K cost slabs bins = true) :
    Low (thermal e t) t a (val c₀) (val K) (val cost) ∧
    ∀ k ∈ Icc (val K) 26, Mid (thermal e t) t a (val c₀) (val c₂) k := by
  have hb : BoxData t a l A := ⟨ht,ht',ha,hq,hl⟩
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at hcheck
  obtain ⟨⟨⟨hp,hu⟩,hlow⟩,hs⟩ := hcheck
  exact ⟨low_ok hb hp hf hlow,fun _ hk => sweep_ok hb hp hf hu hk hs⟩

end HawkingRadiation.Uniform.ColdWall.Checker
