import HawkingRadiation.ColdWallCheckerBudget

/-! # Soundness of a finite-frequency interval -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

lemma exponential {V k R u : ℝ} {v j : ℕ} (hV : V ≤ val v) (hk : val j ≤ k)
    (hj : 0 < j) (hR : 0 < R) (hu : 0 < u) :
    exp (V/k) ≤ (exp (-(↑v/(j:ℝ))) * (val j*R*u)^2)⁻¹ * (k*R*u)^2 := by
  have hp := val_pos hj
  calc exp (V/k)
    _ ≤ exp (val v/val j) := exp_le_exp.mpr (div_le_div₀ (val_nonneg' _) hV hp hk)
    _ = (exp (-(↑v/(j:ℝ))) * (val j*R*u)^2)⁻¹ * (val j*R*u)^2 := by
      rw [show val v/val j = (v:ℝ)/j by unfold val; ring,exp_neg]
      field_simp
    _ ≤ _ := by gcongr

lemma alternate {k j R u : ℝ} (hk : j ≤ k) (hj : 0 < j) (hR : 0 < R) (hu : 0 < u) :
    3.23^2 ≤ 3.23^2 * (((j*R)^2)^2*u^2)⁻¹ * (k*R)^4 * u^2 := by
  calc (3.23:ℝ)^2
    _ = 3.23^2 * (((j*R)^2)^2*u^2)⁻¹ * (j*R)^4 * u^2 := by field_simp
    _ ≤ _ := by gcongr

variable {g : ℝ → ℝ} {a t k : ℝ} {l A c₀ c₂ j K : ℕ} {u : State}

theorem test_ok (hb : BoxData t a l A) (hj : 0 < j) (hv : Valid g a l A K u)
    (hk : k ∈ Icc (val j) (val K)) (he : test l A c₀ c₂ j K u = true) :
    Mid g t a (val c₀) (val c₂) k := by
  obtain ⟨φ,v,z,p,hc,hX,hY⟩ := hv.waves
  have hT := tBound_ok hv hX.1 hY.1
  obtain ⟨q,hq,hq'⟩ := qBound_ok hb
  obtain ⟨hp,hφ⟩ := hX.1.strictly hv.first
  have hR := (micro j).mul (micro u.R)
  have hf := sq_ok (micro j)
  have hr := (micro c₀).add (((micro c₂).mul hf).mul (Encl.one.add (hf.scale 1 (by decide : 0<50))))
  simp only [Nat.cast_one,Nat.cast_ofNat,mul_one] at hr
  have hrhs : val c₀+val c₂*(val j)^2*(1+(val j)^2/50) ≤
      val c₀+val c₂*k^2*(1+k^2/50) := by
    have := val_nonneg' c₂
    have := val_pos hj
    gcongr <;> exact hk.1
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at he
  rcases he with ⟨hd,hb'⟩|⟨⟨hcut,hd⟩,hb'⟩
  · have hG := ((decay_ok (a:=u.v) hj).mul (sq_ok (hR.mul hφ))).inv hd
    have hh := (budget_ok ((micro K).mul (micro A)) hT.2 hG hq (micro K) hr hb').trans hrhs
    exact ⟨_,_,_,_,_,_,_,_,_,q,_,_,_,hc,val_nonneg' _,hb.range.1,hb.range.2,hk.2,hq',hT.1,
      Or.inl (exponential hv.variation hk.1 hj (val_pos hv.radius) hp),le_rfl,
      hT.2.nonneg,hG.nonneg,hh⟩
  · have hG := (sq_ok (micro 3230000)).mul (((sq_ok (sq_ok hR)).mul (sq_ok hφ)).inv hd)
    rw [show val 3230000 = 3.23 by norm_num [val]] at hG
    have hh := (budget_ok ((micro K).mul (micro A)) hT.2 hG hq (micro K) hr hb').trans hrhs
    have hcut' := test_le ((micro K).mul (micro u.R)) (micro 1200000) hcut
    rw [show val 1200000 = 1.2 by norm_num [val]] at hcut'
    have hcut'' := (mul_le_mul_of_nonneg_right hk.2 (val_nonneg' _)).trans hcut'
    exact ⟨_,_,_,_,_,_,_,_,_,q,_,_,_,hc,val_nonneg' _,hb.range.1,hb.range.2,hk.2,hq',hT.1,
      Or.inr ⟨hcut'',alternate hk.1 (val_pos hj) (val_pos hv.radius) hp⟩,le_rfl,
      hT.2.nonneg,hG.nonneg,hh⟩

end HawkingRadiation.Uniform.ColdWall.Checker
