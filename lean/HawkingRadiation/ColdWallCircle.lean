import HawkingRadiation.ColdWallWitness

/-! # Linear optimization over the wall disk -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer Weyl

def Circle (m y b d : ℝ) := (m-b)^2+y^2 ≤ d*y

def charge (m y ρ : ℝ) :=
  (if 0 ≤ m then ρ else 1)*m^2 +
    (if 0 ≤ m ∨ 0.5 ≤ ρ then ρ else 1-1/(4*ρ))*y^2

def ceiling (b d q ρ : ℝ) :=
  let S := q+ρ*d/2
  ρ*b^2+d*(S+√((ρ*b)^2+S^2))

variable {m y b d q ρ x X H T : ℝ}

theorem Circle.height (hd : Circle m y b d) (hy : 0 < y) : y ≤ d := by
  apply le_of_mul_le_mul_right _ hy
  rw [← sq]
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans hd

theorem Circle.enlarge (hd : Circle m y b d) (hy : 0 < y) {D : ℝ} (h : d ≤ D) :
    Circle m y b D :=
  LE.le.trans hd (mul_le_mul_of_nonneg_right h hy.le)

theorem Circle.project (hd : Circle m y b d) (hy : 0 < y) (u v : ℝ) :
    2*(u*(m-b)+v*(y-d/2)) ≤ d*√(u^2+v^2) := by
  have hp := hy.trans_le (hd.height hy)
  have he : 4*((m-b)^2+(y-d/2)^2) ≤ d^2 := by
    unfold Circle at hd
    linarith
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow d,Real.sq_sqrt (by positivity)]
  have hj := mul_le_mul_of_nonneg_right he (add_nonneg (sq_nonneg u) (sq_nonneg v))
  linarith only [hj,sq_nonneg (u*(y-d/2)-v*(m-b))]

theorem Circle.positive (hd : Circle m y b d) (hy : 0 < y) (hρ : 0 ≤ ρ) (q : ℝ) :
    ρ*m^2+ρ*y^2+2*q*y ≤ ceiling b d q ρ := by
  have he := hd.project hy (ρ*b) (q+ρ*d/2)
  have hj := mul_le_mul_of_nonneg_left (show (m-b)^2+y^2 ≤ d*y from hd) hρ
  unfold ceiling
  linarith only [he,hj]

theorem Circle.negative (hd : Circle m y b d) (hy : 0 < y) (hb : 0 ≤ b)
    (hm : m < 0) (hρ : 0 < ρ) : charge m y ρ ≤ ρ*d^2 := by
  have hd' := hd.height hy
  have he : m^2+y^2 ≤ d*y := by
    unfold Circle at hd
    nlinarith
  rw [charge,ite_eq_right hm.not_ge,one_mul]
  split
  · rename_i h
    have hu : 0.5 ≤ ρ := h.resolve_left hm.not_ge
    have h₁ := mul_nonneg (sub_nonneg.mpr hd') (show 0 ≤ ρ*(d+y)-y by
      nlinarith [hy.trans_le hd'])
    linarith
  · have h₂ : d*y-y^2/(4*ρ) ≤ ρ*d^2 := by
      field_simp
      nlinarith [sq_nonneg (2*ρ*d-y)]
    simp only [div_eq_mul_inv] at h₂ ⊢
    linarith only [he,h₂]

theorem Circle.maximal (hd : Circle m y b d) (hy : 0 < y) (hb : 0 ≤ b)
    (hρ : 0 < ρ) (hq : 0 ≤ q) :
    charge m y ρ + 2*q*y ≤ ceiling b d q ρ := by
  rcases le_or_gt 0 m with hm | hm
  · simpa only [charge,hm,true_or,ite_true] using hd.positive hy hρ.le q
  · have hp := hy.trans_le (hd.height hy)
    have h₁ := hd.negative hy hb hm hρ
    have h₂ := mul_le_mul_of_nonneg_left (hd.height hy) (show 0 ≤ 2*q by positivity)
    have h₃ : q+ρ*d/2 ≤ √((ρ*b)^2+(q+ρ*d/2)^2) := by
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    unfold ceiling
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hp.le,mul_nonneg hρ.le (sq_nonneg b)]

theorem ceiling_upper (hb : 0 ≤ b) (hd : 0 ≤ d) (hq : 0 ≤ q) (hρ : 0 ≤ ρ) :
    ceiling b d q ρ ≤ ρ*b^2+d*(2*q+ρ*d+ρ*b) := by
  have he : √((ρ*b)^2+(q+ρ*d/2)^2) ≤ ρ*b+(q+ρ*d/2) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    nlinarith only [mul_nonneg (show 0 ≤ ρ*b by positivity) (show 0 ≤ q+ρ*d/2 by positivity)]
  unfold ceiling
  linarith only [mul_le_mul_of_nonneg_left he hd]

theorem ceiling_scaled (x H T q ρ : ℝ) :
    ceiling (x*T) (x^2*H) q ρ = x^2*Q x T H q ρ := by
  unfold ceiling Q
  dsimp only
  rw [show (ρ*(x*T))^2 = x^2*ρ^2*T^2 by ring, show ρ*(x^2*H)/2 = ρ*H*x^2/2 by ring]
  ring

theorem ceiling_mono (hb : 0 ≤ b) (hT : b ≤ x*T)
    (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (q : ℝ) :
    ceiling b (x^2*H) q ρ ≤ x^2*Q x T H q ρ := by
  rw [← ceiling_scaled]
  unfold ceiling
  apply add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hT 2) hρ)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add_right (sqrt_le_sqrt (add_le_add_left
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hT hρ) 2) _)) _

theorem Q_nonneg (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (x T : ℝ) :
    0 ≤ Q x T H q ρ := by unfold Q; dsimp only; positivity

theorem Q_mono (hx : 0 ≤ x) (hX : x ≤ X) (hH : 0 ≤ H) (hρ : 0 ≤ ρ) (hq : 0 ≤ q) (T : ℝ) :
    Q x T H q ρ ≤ Q X T H q ρ := by
  have he := pow_le_pow_left₀ hx hX 2
  have hj : q+ρ*H*x^2/2 ≤ q+ρ*H*X^2/2 := by gcongr
  unfold Q
  dsimp only
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hH
  apply add_le_add hj
  apply sqrt_le_sqrt
  exact add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right he (sq_nonneg _)) (sq_nonneg _))
    (pow_le_pow_left₀ (by positivity) hj 2)

theorem Circle.scaled (hd : Circle m y b (x^2*H)) (hy : 0 < y)
    (hb : b ∈ Icc 0 (x*T)) (hx : 0 ≤ x) (hX : x ≤ X) (hH : 0 ≤ H)
    (hρ : 0 < ρ) (hq : 0 ≤ q) :
    charge m y ρ + 2*q*y ≤ x^2*Q X T H q ρ :=
  (hd.maximal hy hb.1 hρ hq).trans ((ceiling_mono hb.1 hb.2 hH hρ.le q).trans
    (mul_le_mul_of_nonneg_left (Q_mono hx hX hH hρ.le hq T) (sq_nonneg _)))

end HawkingRadiation.Uniform.ColdWall
