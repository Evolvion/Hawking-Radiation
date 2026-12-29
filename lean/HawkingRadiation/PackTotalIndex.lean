import HawkingRadiation.PackPlanckBase

/-! # The rational upper endpoint of a thermal sum

The upper frequency is rounded up to the dyadic grid. Replacing π
by its lower decimal bound ensures that the entire requested thermal
range is covered. -/

open Real Set
noncomputable section
namespace HawkingRadiation.Pack.Bin

def topIndex (τ : ℚ) (K : ℕ) : ℤ :=
  ⌈(2^64:ℚ)*K*τ/(4*Planck.p)⌉

variable {τ : ℚ} {K : ℕ} {t : ℝ}

theorem topIndex_pos (hτ : τ ∈ Icc (0.056:ℚ) 1) (hK : K ∈ Icc 32 42) :
    0 < topIndex τ K := by
  have ht := (by norm_num : (0:ℚ) < 0.056).trans_le hτ.1
  have hk := (by decide : (0:ℕ) < 32).trans_le hK.1
  have hp : (0:ℚ) < Planck.p := by norm_num [Planck.p]
  rw [topIndex,Int.ceil_pos]
  positivity

theorem topIndex_bound (hτ : τ ∈ Icc (0.056:ℚ) 1) (hK : K ∈ Icc 32 42)
    (ht : t = (τ:ℝ)/(4*π)) :
    (topIndex τ K:ℝ)/(2^64*t) - K ∈ Icc (0:ℝ) (1/10^14) := by
  let a := (2^64:ℚ)*K*τ/(4*Planck.p)
  have hl : (a:ℝ) ≤ topIndex τ K := by exact_mod_cast Int.le_ceil a
  have hu : (topIndex τ K:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast (Int.ceil_lt_add_one a).le
  have hk : (K:ℝ) ≤ 42 := by exact_mod_cast hK.2
  have hτ' : (0.056:ℝ) ≤ τ := by
    exact (Rat.cast_le (K := ℝ)).mpr hτ.1
  have hpτ := (by norm_num : (0:ℝ) < 0.056).trans_le hτ'
  have h₀ : 1/1000 ≤ t := by
    rw [ht,le_div_iff₀ (by positivity)]
    linarith only [hτ',pi_lt_d20]
  have h₁ := (by norm_num : (0:ℝ) < 1/1000).trans_le h₀
  have hd : (0:ℝ) < 2^64*t := by positivity
  have he : (a:ℝ)/(2^64*t) = K*Planck.scale := by
    have := Planck.p_pos
    rw [ht,Planck.scale]
    unfold a
    push_cast
    field_simp
  have hₘ : (1:ℝ)/(2^64*t) ≤ 1/10^16 := by
    rw [div_le_iff₀ hd]
    linarith only [h₀]
  have hₗ := div_le_div_of_nonneg_right hl hd.le
  have hᵤ := div_le_div_of_nonneg_right hu hd.le
  rw [he] at hₗ
  rw [add_div,he] at hᵤ
  have hs := Planck.scale_bounds
  exact ⟨sub_nonneg.mpr ((le_mul_of_one_le_right (Nat.cast_nonneg K) hs.1).trans hₗ),
    by linarith only [hᵤ,hₘ,mul_le_mul_of_nonneg_left hs.2 (Nat.cast_nonneg K),hk]⟩

theorem topIndex_high (hτ : τ ∈ Icc (0.056:ℚ) 1) (hK : K ∈ Icc 32 42)
    (ht : t = (τ:ℝ)/(4*π)) : (topIndex τ K:ℝ)/(2^64*t) ≤ 43 := by
  linarith only [(topIndex_bound hτ hK ht).2,show (K:ℝ) ≤ 42 by exact_mod_cast hK.2]

end HawkingRadiation.Pack.Bin
