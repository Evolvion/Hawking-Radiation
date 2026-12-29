import HawkingRadiation.ColdWallRowEnergy

/-!
# An incoming-row discount from the observed wall

The optical mass controls the speed on two inner intervals. We use the
larger interval when the upper coefficient is below one half. This keeps
the coefficient of the imaginary square small even when the real part
is negative, in which case the real row uses plain contraction.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer

variable {e : Exterior} {k t a ρ : ℝ} {P Z : Solution (thermal e t) k (Ioi t)}

def Eligible (x ρ : ℝ) : Prop :=
  min 1 (0.41+0.82*x^2) ≤ ρ ∨ (ρ = 0.46 ∧ x ≤ 0.33)

theorem Eligible.pos {x ρ : ℝ} (h : Eligible x ρ) : 0 < ρ := by
  rcases h with h | h
  · exact lt_of_lt_of_le (lt_min (by norm_num) (by positivity)) h
  · linarith [h.1]

namespace Rows

private theorem floor {b L : ℝ} (ht : 0 < t) (hk : 0 < k)
    (hw : ColdBox.Wall (thermal e t) t a) (hb : t < b)
    (hL : 1 ≤ L) (hbL : 0.65*a*L ≤ (L-1)*b) (r : ℝ) (hr : r ∈ Icc b a) :
    k/thermal e t r ≤ L*k := by
  have hh := hb.trans_le hr.1
  have hr₀ := ht.trans hh
  have hg := (thermal_speed e ht).pos hh
  have hu := ColdBox.dip_outer (D := 1-thermal e t r) ht hh hr.2 (by linarith)
  rw [hw.speed] at hu
  have h₀ : 1 ≤ L*thermal e t r := by
    apply le_of_mul_le_mul_right _ hr₀
    linarith only [mul_le_mul_of_nonneg_right hu (zero_le_one.trans hL),hbL,
      mul_le_mul_of_nonneg_left hr.1 (sub_nonneg.mpr hL)]
  rw [div_le_iff₀ hg]
  linarith only [mul_le_mul_of_nonneg_left h₀ hk.le]

private theorem inner (ht : 0 < t) (hw : ColdBox.Wall (thermal e t) t a) :
    t < 0.78*a := by
  have ha := ht.trans hw.start
  have hh : t/a < 0.78 := by nlinarith only [hw.ratio,sq_nonneg (t/a-0.78)]
  exact (div_lt_iff₀ ha).mp hh

theorem discount_nonneg (hi : Incoming Z) (ht : 0 < t) (hk : 0 < k)
    (hw : ColdBox.Wall (thermal e t) t a) (hρ : Eligible (k*a) ρ)
    {p m : ℝ} (hp : 0 ≤ p) (hm : 0 ≤ m) :
    evalSq Z a p m ≤ p^2 + ρ*m^2 := by
  rcases le_or_gt 1 ρ with h' | h'
  · exact ((hi.contracts ht hw.start).dual p m).trans
      (add_le_add le_rfl (le_mul_of_one_le_left (sq_nonneg m) h'))
  have ha₀ := mul_pos hk (ht.trans hw.start)
  have h : 0.4096 + 512/1125*(k*a)^2 ≤ ρ := by
    rcases hρ with h | ⟨h,h'⟩
    · linarith only [(min_le_iff.mp h).resolve_left h'.not_ge,sq_nonneg (k*a)]
    · nlinarith only [h,pow_le_pow_left₀ ha₀.le h' 2]
  have ha := ht.trans hw.start
  have hb : t < 0.8*a := by linarith [inner ht hw]
  have hs : Slab (thermal e t) t a k (0.8*a) ((16/3)*k) := by
    refine ⟨thermal_speed e ht, ht, hk, hb, by linarith, by positivity, ?_,
      floor ht hk hw hb (by norm_num) (by linarith)⟩
    rcases hρ with hx | hx
    · nlinarith only [(min_le_iff.mp hx).resolve_left h'.not_ge,h',sq_nonneg (k*a-15/16)]
    · linarith [hx.2]
  refine (subwall hs hi hp hm).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
  rw [show envelope a (0.8*a) ((16/3)*k) = 0.4096 + 512/1125*(k*a)^2 by
    unfold envelope; field_simp; ring]
  linarith only [h,sq_nonneg (k*a)]

theorem discount_small (hi : Incoming Z) (ht : 0 < t) (hk : 0 < k)
    (hw : ColdBox.Wall (thermal e t) t a) (hρ : Eligible (k*a) ρ)
    (hρ' : ρ < 0.5) : evalSq Z a 0 1 ≤ 1 - 1/(4*ρ) := by
  have h : (0.41+0.82*(k*a)^2 ≤ ρ) ∨ (ρ = 0.46 ∧ (k*a)^2 ≤ 0.33^2) := by
    rcases hρ with hh | ⟨hh,hx⟩
    · exact .inl ((min_le_iff.mp hh).resolve_left (by linarith))
    · exact .inr ⟨hh,pow_le_pow_left₀ (mul_pos hk (ht.trans hw.start)).le hx 2⟩
  have hx : (k*a)^2 ≤ 0.11 := by rcases h with h | h <;> linarith
  have ha := ht.trans hw.start
  have hs : Slab (thermal e t) t a k (0.78*a) (6*k) := by
    have hb := inner ht hw
    refine ⟨thermal_speed e ht, ht, hk, hb, by linarith, by positivity, ?_,
      floor ht hk hw hb (by norm_num) (by linarith)⟩
    nlinarith only [hx,sq_nonneg (k*a-25/33)]
  have he := subwall hs hi (p := 0) le_rfl zero_le_one
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,one_pow,mul_one,
    show envelope a (0.78*a) (6*k) = 0.37015056+0.766656*(k*a)^2 by
      unfold envelope; field_simp; ring] at he
  rcases h with h | ⟨hfix,hb'⟩
  case inr =>
    rw [hfix]
    linarith only [he,hb']
  have hh : 0.41 ≤ ρ := by linarith [sq_nonneg (k*a)]
  have hpos : 0 < ρ := by linarith
  refine he.trans (le_trans (b := ρ - 0.03) (by linarith only [h,sq_nonneg (k*a)]) ?_)
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  nlinarith only [hh,mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hρ'.le)]

end Rows

/-- Discount the velocity coordinate of the real and imaginary rows.
The determinant contribution remains exact. -/
theorem row_discount (ho : Outgoing P) (hi : Incoming Z) (ht : 0 < t) (hk : 0 < k)
    (hw : ColdBox.Wall (thermal e t) t a)
    (hρ : Eligible (k*a) ρ) :
    P.N a / P.D Z a ≤ 1 + (if 0 ≤ (P.M a).re then ρ else 1)*(P.M a).re^2 +
      (if 0 ≤ (P.M a).re ∨ 0.5 ≤ ρ then ρ else 1-1/(4*ρ))*(P.M a).im^2 +
      2*(t/a)^2*(P.M a).im := by
  have hre : Rows.evalSq Z a 1 (P.M a).re ≤
      1 + (if 0 ≤ (P.M a).re then ρ else 1)*(P.M a).re^2 := by
    split
    · rename_i h
      simpa only [one_pow] using Rows.discount_nonneg hi ht hk hw hρ zero_le_one h
    · rw [one_mul]
      simpa only [Rows.evalSq,one_pow] using (hi.contracts ht hw.start).dual 1 (P.M a).re
  have him : Rows.evalSq Z a 0 1 ≤
      (if 0 ≤ (P.M a).re ∨ 0.5 ≤ ρ then ρ else 1-1/(4*ρ)) := by
    split
    · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),zero_add,one_pow,mul_one] using
        Rows.discount_nonneg hi ht hk hw hρ (p := 0) le_rfl zero_le_one
    · rename_i h
      exact Rows.discount_small hi ht hk hw hρ (lt_of_not_ge (fun hh => h (.inr hh)))
  have he : Complex.normSq (Z.field a + P.M a * Z.velocity a) =
      Rows.evalSq Z a 1 (P.M a).re + Rows.evalSq Z a 0 1 * (P.M a).im^2 +
        2*(t/a)^2*(P.M a).im := by
    have hu := normSq_identity 1 (P.M a) (Z.field a) (Z.velocity a)
    rw [one_mul, hi.area ht hw.start, show wedge 1 (P.M a) = (P.M a).im by simp [wedge]] at hu
    rw [hu]
    simp only [rowNorm,Rows.evalSq,Complex.one_re,Complex.one_im]
    ring
  rw [ho.wall_eq ht hk hw.start Z, div_div_eq_mul_div,
    mul_div_cancel_left₀ _ (ho.N_pos ht.le hk hw.start).ne',he]
  exact add_le_add (add_le_add hre (mul_le_mul_of_nonneg_right him (sq_nonneg _))) le_rfl

end HawkingRadiation.Uniform.ColdWall
