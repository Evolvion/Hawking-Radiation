import HawkingRadiation.WarmBoxes

/-! A fixed-point exponential enclosure via 18 halvings, 16 Taylor terms
with one unit of truncation error and 18 directed squarings. -/
namespace HawkingRadiation.Uniform.Warm
open Real

def horner (a b : ℕ) : ℕ → Box
  | 0 => unit
  | n+1 => plus unit (ratio (horner a b n) a (b*(15-n)))

noncomputable def poly (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1 + poly x n * x / (↑(15-n:ℕ):ℝ)

private lemma horner_ok {b : ℕ} (a : ℕ) (hb : 0 < b) (n : ℕ) (hn : n ≤ 15) :
    Encl (horner a b n) (poly ((a:ℝ)/b) n) := by
  induction n with
  | zero => exact Encl.one
  | succ n ih =>
    have hv : 0 < b*(15-n) := Nat.mul_pos hb (by omega)
    have hh := Encl.one.add ((ih (by omega)).scale a hv)
    rw [horner,poly]
    rw [Nat.cast_mul,← div_div,mul_div_assoc _ (a:ℝ)] at hh
    exact hh

private lemma poly_eq (x : ℝ) :
    poly x 15 = ∑ i ∈ Finset.range 16, x^i/(i.factorial:ℝ) := by
  norm_num [poly,Finset.sum_range_succ,Nat.factorial]
  ring

private lemma poly_error {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) (1/128)) :
    poly x 15 ≤ exp x ∧ exp x ≤ poly x 15 + val 1 := by
  rw [poly_eq]
  have hu := exp_bound' hx.1 (hx.2.trans (by norm_num)) (by decide : 0 < 16)
  refine ⟨sum_le_exp_of_nonneg hx.1 _,hu.trans (add_le_add_right ?_ _)⟩
  have hh := pow_le_pow_left₀ hx.1 hx.2 16
  norm_num [val,S,Nat.factorial] at hh ⊢
  linarith

def baseExp (a b : ℕ) : Box := plus (horner a b 15) (0,1)

lemma baseExp_ok {a b : ℕ} (hb : 0 < b) (hx : (a:ℝ)/b ≤ 1/128) :
    Encl (baseExp a b) (exp ((a:ℝ)/b)) := by
  have he := poly_error (x := (a:ℝ)/b) ⟨by positivity,hx⟩
  have hh := horner_ok a hb 15 le_rfl
  have hv : Encl (0,1) (exp ((a:ℝ)/b) - poly ((a:ℝ)/b) 15) := by
    refine ⟨?_,?_⟩
    · simpa only [val,Nat.cast_zero,zero_div] using sub_nonneg.mpr he.1
    · exact sub_le_iff_le_add'.mpr he.2
  simpa only [add_sub_cancel,baseExp] using hh.add hv

private lemma baseExp_pos (a b : ℕ) : 1 ≤ (baseExp a b).1 := by
  change 1 ≤ S+_+0
  exact le_trans (show 1 ≤ S by decide) (by omega)

def power2 (A : Box) : ℕ → Box
  | 0 => A
  | n+1 => times (power2 A n) (power2 A n)

theorem power2_ok {A : Box} {x : ℝ} (ha : Encl A x) (n : ℕ) :
    Encl (power2 A n) (x^(2^n:ℕ)) := by
  induction n with
  | zero => simpa [power2] using ha
  | succ n ih =>
    rw [power2,pow_succ,pow_mul,sq]
    exact ih.mul ih

def decay (a b : ℕ) : Box :=
  if a ≤ 2048*b then power2 (recip (baseExp a (b*262144))) 18 else (0,S)

theorem decay_ok {a b : ℕ} (hb : 0 < b) : Encl (decay a b) (exp (-((a:ℝ)/b))) := by
  unfold decay
  split
  · rename_i h
    have hu : (a:ℝ)/(↑(b*262144):ℝ) ≤ 1/128 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      push_cast
      linarith [show (a:ℝ) ≤ 2048*b by exact_mod_cast h]
    have hn := power2_ok ((baseExp_ok (by positivity) hu).inv (baseExp_pos _ _)) 18
    rw [← exp_neg,← exp_nat_mul] at hn
    norm_num at hn
    rwa [show (262144:ℝ)*(a/(b*262144)) = (a/b:ℝ) by ring] at hn
  · exact ⟨by simp [val,(exp_pos _).le],(exp_le_one_iff.mpr (by simp; positivity)).trans Encl.one.2⟩

end HawkingRadiation.Uniform.Warm
