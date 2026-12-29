import HawkingRadiation.ColdBoxPanels
import HawkingRadiation.WarmCert

/-! # Directed rounding of the dip-profile transfer
A panel shares one base exponential among all ten probes.
-/
namespace HawkingRadiation.Uniform.ColdBox
open Warm Real

def slowPow (e : Box) : ℕ → Box
  | 0 => unit
  | s+1 => times (slowPow e s) e

def row (e : Box) (m : ℕ) (d : ℕ × ℕ) (u : Boxes) : Boxes :=
  let h := ratio (minus unit e) d.2 d.1
  let j := ratio (minus unit h) d.2 d.1
  let p := plus u.1 u.2
  (plus (plus u.1 (ratio (times p j) 1 (m*(m+1)))) (ratio (times u.2 h) 1 (m+1)),
   plus (plus (times u.2 e) (ratio (times p (minus h j)) 1 (m*(m+1))))
    (ratio (times u.1 h) 1 (m+1)))

def factor (s m j : ℕ) (ds : List Test) :=
  (2*s*top m j,100*ceiling m j ds*bot m j*m)

def frame (s m j σ : ℕ) (ds : List Test) (u : Boxes) :=
  let d := factor s m j ds
  let e := slowPow (decay d.1 d.2) σ
  row e m (d.1*σ,d.2) u

def replay (s m σ : ℕ) (ds : List Test) : ℕ → Boxes
  | 0 => (unit,(0,0))
  | j+1 => frame s m j σ ds (replay s m σ ds j)

def output (s m n σ : ℕ) (ds : List Test) : Box :=
  let u := replay s m σ ds n
  plus u.1 (ratio (plus u.1 u.2) (100*scale*bot m n) (2*s*σ*top m n))

noncomputable def scaleS (s : ℕ) := (s:ℝ)/100

variable {m s σ j n : ℕ} {e : Exterior} {ds : List Test} {d : ℕ × ℕ}

private lemma slowPow_ok {e : Box} {x : ℝ} (he : Encl e (exp (-x))) (σ : ℕ) :
    Encl (slowPow e σ) (exp (-(x*σ))) := by
  induction σ with
  | zero => simpa [slowPow] using Encl.one
  | succ σ ih =>
    rw [slowPow,Nat.cast_succ,mul_add,mul_one,neg_add,exp_add]
    exact ih.mul he

lemma row_ok {e : Box} {z : ℝ} (he : Encl e (exp (-z))) (hm : 0 < m) (hd : 0 < d.1 ∧ 0 < d.2)
    (hz : z = (↑d.1:ℝ)/d.2) {v : Boxes} {u : Pair} (hu : Wrap v u) :
    Wrap (row e m d v) (update m z u) := by
  have hz' : 0 < z := hz.symm ▸ div_pos (by exact_mod_cast hd.1) (by exact_mod_cast hd.2)
  have hh : Encl (ratio (minus unit e) d.2 d.1) (H z) := by
    have hh := (Encl.one.sub he (exp_le_one_iff.mpr (by linarith))).scale d.2 hd.1
    rwa [H,show (1-exp (-z))/z = (1-exp (-z))*d.2/d.1 by rw [hz,div_div_eq_mul_div]]
  have hj : Encl (ratio (minus unit (ratio (minus unit e) d.2 d.1)) d.2 d.1)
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


theorem replay_ok (h : Profile e m ds) (hs : 0 < s) (hσ : 0 < σ) (n : ℕ) :
    Wrap (replay s m σ ds n) (sweep m ds n (scaleS s*σ)) := by
  have hm := h.mesh
  induction n with
  | zero => exact ⟨Encl.one,Encl.zero⟩
  | succ j ih =>
    have hv := h.level j
    have hu := top_pos m j
    have hb := bot_pos hm j
    let d := factor s m j ds
    have hd : 0 < d.1 ∧ 0 < d.2 := by dsimp [d,factor]; constructor <;> positivity
    have he := slowPow_ok (decay_ok (a := d.1) hd.2) σ
    have hx : thick m ds j (scaleS s*σ) = (d.1:ℝ)/d.2*σ := by
      unfold thick read rad scaleS
      dsimp only [d,factor]
      push_cast
      field_simp
    rw [← hx] at he
    rw [replay,sweep]
    exact row_ok (d := (d.1*σ,d.2)) he hm ⟨Nat.mul_pos hd.1 hσ,hd.2⟩
      (by rw [hx]; dsimp; push_cast; ring) ih

theorem output_ok (h : Profile e m ds) (hs : 0 < s) (hσ : 0 < σ) (n : ℕ) :
    Encl (output s m n σ ds) (amp m ds n (scaleS s*σ)) := by
  have hn := top_pos m n
  have hb := bot_pos h.mesh n
  have hr := replay_ok h hs hσ n
  have hh := hr.1.add ((hr.1.add hr.2).scale (100*scale*bot m n)
    (show 0 < 2*s*σ*top m n by positivity))
  dsimp only [amp,rad,scaleS]
  convert hh using 1
  · rfl
  unfold scaleS
  push_cast
  field_simp

end HawkingRadiation.Uniform.ColdBox
