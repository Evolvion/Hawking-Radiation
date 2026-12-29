import HawkingRadiation.WarmSignedLimit

/-! Real positive panel updates for the Poisson probe at frequency iσ. -/
noncomputable section
namespace HawkingRadiation.Uniform.Warm
open Real Stair

abbrev Pair := ℝ × ℝ

def H (z : ℝ) := (1-exp (-z))/z
def J (z : ℝ) := (1-H z)/z

def update (m z : ℝ) (u : Pair) : Pair :=
  (u.1+(u.1+u.2)*J z/(m*(m+1))+u.2*H z/(m+1),
   u.2*exp (-z)+(u.1+u.2)*(H z-J z)/(m*(m+1))+u.1*H z/(m+1))

def embed (u : Pair) : State := (u.1,u.2)

lemma H_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ H z :=
  div_nonneg (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))) hz.le

lemma J_nonneg {z : ℝ} (hz : 0 < z) : 0 ≤ J z := by
  apply div_nonneg _ hz.le
  rw [sub_nonneg,H,div_le_one hz]
  linarith [add_one_le_exp (-z)]

lemma J_le {z : ℝ} (hz : 0 < z) : J z ≤ H z := by
  rw [J,div_le_iff₀ hz,H,exp_neg]
  field_simp
  linarith [add_one_le_exp z]

lemma update_pos {m z : ℝ} {u : Pair} (hm : 0 < m) (hz : 0 < z)
    (hu : 1 ≤ u.1 ∧ 0 ≤ u.2) : 1 ≤ (update m z u).1 ∧ 0 ≤ (update m z u).2 := by
  have ha := zero_lt_one.trans_le hu.1
  have hb := hu.2
  have hh := H_nonneg hz
  have hj := J_nonneg hz
  have hj' := sub_nonneg.mpr (J_le hz)
  constructor
  · exact hu.1.trans ((le_add_of_nonneg_right (by positivity)).trans
      (le_add_of_nonneg_right (by positivity)))
  · dsimp only [update]; positivity

private lemma panel {l r v k : ℝ} (hl : 0 < l) (hr : l < r)
    (hv : 0 < v) (hk : 0 < k) (u : Pair) :
    step v l r k (embed u) =
    embed (update (l/(r-l)) (2*k*v*(r-l)) u) := by
  let z := 2*k*v*(r-l)
  have he : E (rate v k) l r = (exp (-z) : ℝ) := by
    unfold E rate z
    rw [Complex.ofReal_exp]
    push_cast
    ring_nf
  let p := A (rate v k) l (embed u) r
  have hh : p =
      (↑(u.1+(u.1+u.2)*J z/(l/(r-l)*(l/(r-l)+1)) + u.2*H z/(l/(r-l)+1)) : ℂ) := by
    have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
    have hr' := Complex.ofReal_ne_zero.mpr (hl.trans hr).ne'
    have hd : (r:ℂ)-l ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
    have hq : (l:ℂ)/(r-l)+1 = r/(r-l) := by field_simp; ring
    have hv' := Complex.ofReal_ne_zero.mpr hv.ne'
    have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
    unfold p A N
    rw [he]
    simp only [embed,J,H,z,rate]
    push_cast
    rw [hq]
    field_simp
    ring
  have hs : P (rate v k) l (embed u) r + (u.1:ℂ) =
      ↑((update (l/(r-l)) z u).1+(update (l/(r-l)) z u).2) := by
    have hl' := Complex.ofReal_ne_zero.mpr hl.ne'
    have hr' := Complex.ofReal_ne_zero.mpr (hl.trans hr).ne'
    have hd : (r:ℂ)-l ≠ 0 := by
      rw [← Complex.ofReal_sub]; exact Complex.ofReal_ne_zero.mpr (sub_pos.mpr hr).ne'
    have hq : (l:ℂ)/(r-l)+1 = r/(r-l) := by field_simp; ring
    have hv' := Complex.ofReal_ne_zero.mpr hv.ne'
    have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
    unfold P
    rw [he]
    simp only [embed,update,H,z,rate]
    push_cast
    rw [hq]
    field_simp
    ring
  refine Prod.ext hh ?_
  rw [Complex.ofReal_add] at hs
  change B (rate v k) l (embed u) r = ↑(update (l/(r-l)) z u).2
  rw [eq_sub_iff_add_eq' |>.mpr hs.symm]
  change A (rate v k) l (embed u) r = ↑(update (l/(r-l)) z u).1 at hh
  rw [← hh]
  unfold A B embed
  dsimp only
  ring

lemma step_update {n m v k : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hv : 0 < v) (hk : 0 < k) (u : Pair) :
    step v (n/(m+1)) (n/m) k (embed u) =
      embed (update m (2*k*v*n/(m*(m+1))) u) := by
  have hd : n/(m+1) < n/m := div_lt_div_of_pos_left hn hm (by linarith)
  rw [panel (by positivity) hd hv hk,show n/m-n/(m+1) = n/(m*(m+1)) by field_simp; ring,
    show n/(m+1)/(n/(m*(m+1))) = m by field_simp]
  ring_nf

end HawkingRadiation.Uniform.Warm
