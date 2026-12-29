import HawkingRadiation.ColdWallCheckerRun

/-! # Soundness of the low-frequency certificate -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

structure BoxData (t a : ℝ) (l A : ℕ) : Prop where
  time : 0 < t
  small : t ≤ 0.00876
  wall : t < a
  ratio : (t/a)^2 ≤ 0.193
  range : a ∈ Icc (val l) (val A)

variable {g : ℝ → ℝ} {a t : ℝ} {l A c₀ K cost : ℕ} {xs : List Slab}

lemma val_nonneg' (n : ℕ) : 0 ≤ val n := by unfold val; positivity

theorem qBound_ok (hb : BoxData t a l A) :
    ∃ q, Encl (qBound l) q ∧ (t/a)^2 ≤ q := by
  have hh : Encl (exactNat 193000) 0.193 := by
    simpa only [show val 193000 = 0.193 by norm_num [val]] using micro 193000
  unfold qBound
  split
  · exact ⟨_,hh,hb.ratio⟩
  rename_i h
  have hp := Nat.pos_of_ne_zero h
  have hu : t/a ≤ ↑(8760:ℕ)/(l:ℝ) := by
    refine le_trans (div_le_div₀ (by norm_num : (0:ℝ) ≤ 0.00876) hb.small
      (val_pos hp) hb.range.1) ?_
    unfold val
    push_cast
    exact le_of_eq (by ring)
  exact ⟨_,min_ok hh (sq_ok (unit_ratio 8760 hp)),le_min hb.ratio
    (pow_le_pow_left₀ (div_nonneg hb.time.le (hb.time.trans hb.wall).le) hu 2)⟩

theorem low_ok (hb : BoxData t a l A) (hk : 0 < K) (hf : Floors g a xs)
    (he : low l A c₀ K cost xs = true) :
    Low g t a (val c₀) (val K) (val cost) := by
  unfold low at he
  split at he
  · contradiction
  rename_i w hw
  simp only [Bool.and_eq_true] at he
  obtain ⟨⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩,h₆⟩ := he
  have hv := run_ok hk hf hw
  obtain ⟨u,v,z,p,hc,hX,hY⟩ := hv.waves
  have hT := tBound_ok hv hX.1 hY.1
  obtain ⟨q,hq,hr⟩ := qBound_ok hb
  have hφ := (hX.1.strictly hv.first).2
  have hp := single (lower w.X.1).1
  have hK := micro K
  have hR := micro w.R
  have hA := micro A
  refine ⟨_,_,_,_,_,_,_,_,q,_,_,hc,val_nonneg' _,hb.range.1,hb.range.2,val_pos hk,
    hr,hφ.1,?_,?_,hT.1,hT.2.nonneg,?_,test_le (sq_ok (hT.2.mul hK)) (micro c₀) h₄,?_,?_⟩
  · have hh := test_le (micro 538000) hp h₁
    norm_num [val] at hh ⊢
    exact hh
  · have hh := test_le (hK.mul hR) (micro 1200000) h₂
    norm_num [val] at hh ⊢
    exact hh
  · have hh := test_le (((hT.2.mul hK).mul hA).add (hq.scale 2 (by decide : 0 < 1)))
      (micro 400000) h₃
    rw [show val 400000 = 0.4 by norm_num [val]] at hh
    push_cast at hh
    linarith
  · have hh := test_le (micro 882000)
      ((((sq_ok hp).mul hp).mul (sq_ok (sq_ok hR))).mul (micro cost)) h₅
    rw [show val 882000 = 0.882 by norm_num [val]] at hh
    have hu := positive_val hv.first
    have hw' := val_pos hv.radius
    rw [div_le_iff₀ (by positivity)]
    linarith
  · have hh := test_le (hK.mul hA) (micro 330000) h₆
    rw [show val 330000 = 0.33 by norm_num [val]] at hh
    exact hh

end HawkingRadiation.Uniform.ColdWall.Checker
