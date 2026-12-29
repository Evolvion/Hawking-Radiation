import HawkingRadiation.ColdBoxExclusion
import HawkingRadiation.ColdWallCheckerData

/-! # Summing the variation bound from verified floors
For each slab a second floor is computed by scanning as far as
one and a half times its right endpoint.
-/
open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox
open Transfer ColdWall
open ColdWall.Checker (Slab Floors)

def Steps (g : ℝ → ℝ) (r : ℝ) : List Slab → Prop
  | [] => True
  | (R,h,_)::xs => r ≤ read R ∧ (∀ s ∈ Icc r (read R), read h ≤ g s) ∧ Steps g (read R) xs

def after (q : ℕ) : List Slab → ℕ
  | [] => 0
  | (R,h,_)::xs => if 3*q ≤ 2*R then h else min h (after q xs)

def stepCheck (r R v w h y : ℕ) :=
  let L := 10*r*R*v
  let M := 10*r*R*w
  let F := (R-r)*scale
  decide (M+19125000*F ≤ L+18*h*F) ||
    decide (M+15125000*F ≤ L+(2*h+12*min h y)*F)

def verify (r v : ℕ) : List Slab → Bool
  | [] => decide (1512500*scale ≤ r*v)
  | (R,h,w)::xs => stepCheck r R v w h (after R ((R,h,w)::xs)) && verify R w xs

def verified : List Slab → Bool
  | [] => true
  | (R,_,v)::xs => verify R v xs

variable {e : Exterior} {t a : ℝ} {xs : List Slab} {r R v w h y q : ℕ}

private theorem after_floor (ht : 0 < t) (ha : t < a)
    (hf : Steps (thermal e t) a xs) {s : ℝ} (hs : a ≤ s) (hu : s ≤ 1.5*read q) :
    read (after q xs) ≤ thermal e t s := by
  induction xs generalizing a with
  | nil =>
    rw [after,read,Nat.cast_zero,zero_div]
    exact ((thermal_speed e ht).pos (ha.trans_le hs)).le
  | cons p xs ih =>
    obtain ⟨R,h,w⟩ := p
    rw [Steps] at hf
    rw [after]
    split
    · rename_i hq
      have hh : (3:ℝ)*q ≤ 2*R := by exact_mod_cast hq
      apply hf.2.1 s
      refine ⟨hs,hu.trans ?_⟩
      unfold read
      field_simp
      linarith
    rcases le_total s (read R) with hR|hR
    · exact (read_mono (min_le_left _ _)).trans (hf.2.1 _ ⟨hs,hR⟩)
    exact (read_mono (min_le_right _ _)).trans (ih (ha.trans_le hf.1) hf.2.2 hR)

private theorem step_arith (hr : 0 < read r) (hR : read r ≤ read R)
    (hc : stepCheck r R v w h y = true) :
    read w + (1.5125-reward (read h) (read y))*(1/read r-1/read R) ≤ read v := by
  have hr' : 0 < r := by simpa [read,scale] using hr
  have hrR : r ≤ R := by exact_mod_cast (div_le_div_iff_of_pos_right unit_pos).mp hR
  have hR' := hr'.trans_le hrR
  have hh (z : ℝ) (hz : z ≤ reward (read h) (read y))
      (hs : read w + (1.5125-z)*(1/read r-1/read R) ≤ read v) :
      read w + (1.5125-reward (read h) (read y))*(1/read r-1/read R) ≤ read v := by
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (sub_le_sub_left hz _) (sub_nonneg.mpr (one_div_le_one_div_of_le hr hR)))) hs
  rw [stepCheck,Bool.or_eq_true] at hc
  rcases hc with h₁|h₂
  · have hl := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true h₁)
    refine hh _ (le_max_left _ _) ?_
    unfold read scale
    unfold scale at hl
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_sub hrR] at hl ⊢
    field_simp
    linarith only [hl]
  · have hl := Nat.cast_le (α := ℝ) |>.mpr (of_decide_eq_true h₂)
    refine hh _ (le_max_right _ _) ?_
    rw [show min (read h) (read y) = read (min h y) from
      (show Monotone read from fun _ _ h => read_mono h).map_min.symm]
    unfold read scale
    unfold scale at hl
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_sub hrR] at hl ⊢
    field_simp
    linarith only [hl]

lemma val_read (n : ℕ) : Checker.val n = read n := by norm_num [Checker.val,read,scale]

private theorem verify_ok (ht : 0 < t) (hr : t < read r)
    (hf : Steps (thermal e t) (read r) xs) (hc : verify r v xs = true) :
    V (thermal e t) (read r) ≤ read v ∧ Floors (thermal e t) (read r) xs := by
  induction xs generalizing r v with
  | nil =>
    rw [verify,decide_eq_true_eq] at hc
    refine ⟨(V_le e ht hr).trans ?_,trivial⟩
    have hh := Nat.cast_le (α := ℝ) |>.mpr hc
    rw [div_le_iff₀ (ht.trans hr)]
    norm_num [read,scale] at hh ⊢
    linarith
  | cons p xs ih =>
    obtain ⟨R,h,w⟩ := p
    have hh := hf
    rw [Steps] at hf
    rw [verify,Bool.and_eq_true] at hc
    obtain ⟨hv,hf'⟩ := ih (hr.trans_le hf.1) hf.2.2 hc.2
    have hy : ∀ s ∈ Icc (read r) (read R), read (after R ((R,h,w)::xs)) ≤ thermal e t (1.5*s) := by
      intro s hs
      exact after_floor ht hr hh (by linarith [hs.1,ht.trans hr]) (by linarith [hs.2])
    refine ⟨(V_step e ht hr hf.1 hf.2.1 hy).trans
      ((add_le_add_left hv _).trans (step_arith (ht.trans hr) hf.1 hc.1)),?_⟩
    rw [Floors,val_read,val_read,val_read]
    exact ⟨hf.2.1,hv,hf'⟩

theorem floors (ht : 0 < t) (ha : t < a) (hf : Steps (thermal e t) a xs)
    (hc : verified xs = true) : Floors (thermal e t) a xs := by
  cases xs with
  | nil => trivial
  | cons p xs =>
    obtain ⟨R,h,w⟩ := p
    rw [Steps] at hf
    rw [Floors,val_read,val_read,val_read]
    exact ⟨hf.2.1,verify_ok ht (ha.trans_le hf.1) hf.2.2 hc⟩

end HawkingRadiation.Uniform.ColdBox
