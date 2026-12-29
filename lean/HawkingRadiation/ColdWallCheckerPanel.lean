import HawkingRadiation.ColdWallCheckerTrig

/-! # Enclosing the two real columns on a slab -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

def Column (X : Pair) (u v : ℝ) : Prop := Cover X.1 u ∧ Cover X.2 v

variable {K r R h : ℕ} {u v : ℝ} {X : Pair}

noncomputable def phase (K r R h : ℕ) := val K*(val R-val r)/val h

structure Panel (K r R h : ℕ) : Prop where
  time : 0 < K
  positive : 0 < h
  width : r < R
  cap : phase K r R h ≤ 2.81

theorem panel_ok (hk : 0 < K) (hp : panel K r R h = true) : Panel K r R h := by
  simp only [panel,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨hr,hh⟩,hd⟩ := hp
  have he : (100:ℝ)*K*↑(R-r:ℕ) ≤ 281*h*1000000 := by exact_mod_cast hd
  rw [Nat.cast_sub hr.le] at he
  refine ⟨hk,hh,hr,?_⟩
  unfold phase val
  field_simp
  linarith

namespace Panel
variable (p : Panel K r R h)
include p

theorem phase_eq :
    ↑(K*(R-r):ℕ)/(↑(h*1000000:ℕ):ℝ) = phase K r R h := by
  rw [Nat.cast_mul,Nat.cast_sub p.width.le]
  unfold phase val
  push_cast
  ring

theorem phase_pos : 0 < phase K r R h :=
  div_pos (mul_pos (val_pos p.time) (sub_pos.mpr (val_lt p.width))) (val_pos p.positive)

theorem angle :
    let a := K*(R-r)
    let b := h*1000000
    let d := phase K r R h
    Cover (trig a b 0) (cos d) ∧ Cover (trig a b 1) (sin d/d) ∧
    Cover (scale (trig a b 1) a b) (sin d) ∧
    Cover (clamp (scale (sub (trig a b 0) (trig a b 1)) b a)) ((cos d-sin d/d)/d) := by
  let a := K*(R-r)
  let b := h*1000000
  have ha : 0 < a := Nat.mul_pos p.time (Nat.sub_pos_of_lt p.width)
  have hb : 0 < b := Nat.mul_pos p.positive (by decide)
  have hu : (a:ℝ)/b ≤ 2.81 := p.phase_eq.trans_le p.cap
  have hc := cos_ok ha hb hu
  have hj := sinc_ok ha hb hu
  have hs := hj.scale_ok a hb
  have hw := ((hc.sub_ok hj).scale_ok b ha).clamp_ok
  have he : (a:ℝ)/b = phase K r R h := p.phase_eq
  rw [mul_div_assoc,div_mul_cancel₀ _ (by positivity : (a:ℝ)/b ≠ 0)] at hs
  rw [← div_div_eq_mul_div] at hw
  rw [he] at hc hj hs hw
  exact ⟨hc,hj,hs,hw⟩

theorem advance_ok (hX : Column X u v) :
    Column (advance (transfer K r R h) X)
      (stepU (val r) (val R) (val K) (val h) u v)
      (stepV (val r) (val R) (val K) (val h) u v) := by
  obtain ⟨hc,hj,hs,hw⟩ := p.angle
  have hr := Nat.zero_lt_of_lt p.width
  have he : val r / val R = (r:ℝ)/R := by unfold val; ring
  have hm : 1 - (r:ℝ)/R = (↑(R-r:ℕ):ℝ)/R := by rw [Nat.cast_sub p.width.le]; field_simp
  have hu := hj.scale_ok (R-r) hr
  have ha := (hc.scale_ok r hr).add_ok hu
  have hb := hs.scale_ok r hr
  have hd := (hc.sub_ok hu).scale_ok r hr
  have hg := (hw.scale_ok ((R-r)^2) (pow_pos hr 2)).sub_ok hb
  have h₁ := (ha.mul_ok hX.1).add_ok (hb.mul_ok hX.2)
  have h₂ := (hg.mul_ok hX.1).add_ok (hd.mul_ok hX.2)
  refine ⟨?_,?_⟩
  · convert! h₁ using 1
    unfold stepU phase
    dsimp only
    rw [he,hm]
    ring
  convert! h₂ using 1
  unfold stepV phase
  dsimp only
  rw [he,hm]
  push_cast
  ring

theorem companion_ok :
    Column (companion K r R h)
      (startZ (val r) (val R) (val K) (val h)) (startP (val r) (val R) (val K) (val h)) := by
  obtain ⟨hc,_,hs,_⟩ := p.angle
  have hr := Nat.zero_lt_of_lt p.width
  have hh := Nat.mul_pos p.positive hr
  have hz := (hc.scale_ok 1000000000000 hh).neg_ok
  have hp := (hs.scale_ok 1000000000000 hh).sub_ok
    (hz.scale_ok (h*1000000) (Nat.mul_pos p.time hr))
  refine ⟨?_,?_⟩
  · convert! hz using 1
    unfold startZ phase val
    push_cast
    ring
  convert! hp using 1
  unfold startP startZ phase val
  push_cast
  ring

end Panel
end HawkingRadiation.Uniform.ColdWall.Checker
