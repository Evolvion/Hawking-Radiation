import HawkingRadiation.WarmSignedMesh
import HawkingRadiation.WarmExp

/-! Every integer matrix product encloses the exact imaginary-frequency
transfer and its infinite continuation. -/
namespace HawkingRadiation.Uniform.Warm
open Real Set

abbrev Boxes := Box × Box

def width (a n i s : ℕ) : ℕ × ℕ :=
  (2*s*a*bot n i*n,125663708*top a n i*(n-i)*(n-i+1))

def row (m : ℕ) (d : ℕ × ℕ) (u : Boxes) : Boxes :=
  let e := decay d.1 d.2
  let h := ratio (minus unit e) d.2 d.1
  let j := ratio (minus unit h) d.2 d.1
  let p := plus u.1 u.2
  (plus (plus u.1 (ratio (times p j) 1 (m*(m+1)))) (ratio (times u.2 h) 1 (m+1)),
   plus (plus (times u.2 e) (ratio (times p (minus h j)) 1 (m*(m+1))))
    (ratio (times u.1 h) 1 (m+1)))

def replay (a n s : ℕ) : ℕ → Boxes
  | 0 => (unit,(0,0))
  | j+1 => row (n-(j+1)) (width a n (j+1) s) (replay a n s j)

def output (a n s : ℕ) : Box :=
  let u := replay a n s (n-1)
  plus u.1 (ratio (plus u.1 u.2) 125663708 (2*s*a*n))

def Wrap (v : Boxes) (u : Pair) : Prop := Encl v.1 u.1 ∧ Encl v.2 u.2

variable {a n i s m : ℕ} {d : ℕ × ℕ}

lemma width_pos (ha : temp a ∈ Ioc (0:ℝ) 1) (hi : 0 < i)
    (hn : i < n) (hs : 0 < s) : 0 < (width a n i s).1 ∧ 0 < (width a n i s).2 := by
  have hp : 0 < a := by simpa [temp] using ha.1
  have ht := top_pos ha hi hn
  have hb := bot_pos (hi.trans hn) i
  have hm := Nat.sub_pos_of_lt hn
  have hn' := hi.trans hn
  dsimp only [width]
  constructor <;> positivity

lemma width_eq (hi : 0 < i)
    (hn : i < n) (s : ℕ) :
    (↑(width a n i s).1:ℝ)/(width a n i s).2 = thickness a n i s := by
  have hb := bot_pos (hi.trans hn) i
  simp only [thickness,slow,base,width]
  push_cast
  field_simp

lemma row_ok {z : ℝ} (hm : 0 < m) (hd : 0 < d.1 ∧ 0 < d.2)
    (hz : z = (↑d.1:ℝ)/d.2) {v : Boxes} {u : Pair} (hu : Wrap v u) :
    Wrap (row m d v) (update m z u) := by
  have hz' : 0 < z := hz.symm ▸ div_pos (by exact_mod_cast hd.1) (by exact_mod_cast hd.2)
  have he : Encl (decay d.1 d.2) (exp (-z)) := hz.symm ▸ decay_ok hd.2
  have hh : Encl (ratio (minus unit (decay d.1 d.2)) d.2 d.1) (H z) := by
    have hh := (Encl.one.sub he (exp_le_one_iff.mpr (by linarith))).scale d.2 hd.1
    rwa [H,show (1-exp (-z))/z = (1-exp (-z))*d.2/d.1 by rw [hz,div_div_eq_mul_div]]
  have hj : Encl (ratio (minus unit (ratio (minus unit (decay d.1 d.2)) d.2 d.1)) d.2 d.1)
      (J z) := by
    have hh' : H z ≤ 1 := by rw [H,div_le_one hz']; linarith [add_one_le_exp (-z)]
    have hj := (Encl.one.sub hh hh').scale d.2 hd.1
    rwa [J,show (1-H z)/z = (1-H z)*d.2/d.1 by rw [hz,div_div_eq_mul_div]]
  have hp := hu.1.add hu.2
  have h₁ := (hu.1.add ((hp.mul hj).scale 1 (Nat.mul_pos hm (Nat.succ_pos m)))).add
    ((hu.2.mul hh).scale 1 (Nat.succ_pos m))
  have h₂ := ((hu.2.mul he).add ((hp.mul (hh.sub hj (J_le hz'))).scale 1
    (Nat.mul_pos hm (Nat.succ_pos m)))).add ((hu.1.mul hh).scale 1 (Nat.succ_pos m))
  simp only [Nat.cast_zero,zero_add,mul_one,Nat.cast_mul,Nat.cast_succ] at h₁ h₂
  exact ⟨h₁,h₂⟩

lemma replay_ok (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : i < n) (hs : 0 < s) :
    Wrap (replay a n s i) (sweep a n s i) := by
  induction i with
  | zero => exact ⟨Encl.one,Encl.zero⟩
  | succ i ih =>
    rw [replay,sweep]
    exact row_ok (Nat.sub_pos_of_lt hn) (width_pos ha (by omega) hn hs)
      (width_eq (by omega) hn s).symm (ih (by omega))

theorem output_ok (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : 2 ≤ n) (hs : 0 < s) :
    Encl (output a n s) (amp a n s) := by
  have ha' : 0 < a := by simpa [temp] using ha.1
  have hn' : 0 < n := by omega
  have hh := replay_ok ha (show n-1 < n by omega) hs
  have hu := hh.1.add ((hh.1.add hh.2).scale 125663708 (by positivity : 0 < 2*s*a*n))
  push_cast at hu
  convert hu using 1
  · rfl
  dsimp only [amp,base]
  field_simp

end HawkingRadiation.Uniform.Warm
