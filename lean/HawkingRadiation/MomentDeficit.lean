import HawkingRadiation.MomentAnchor

/-! # A finite deficit estimate with an adjustable excess penalty -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Moment
open Density HawkingRadiation.Inner

def geometric (A M m : ℝ) :=
  constant A m * (3*√M*(4/A^2)*3)

def fixed (A M m B D η : ℝ) :=
  constant A m * (M + 2*(63+2*(3*D+3*tailFactor A m)) +
    3*√M*(4/A^2)*(Density.price η+η*fee A) + B)

variable {e f : Exterior} {t u A M a m B D ρ η : ℝ} {r R : ℝ → ℝ}

theorem geometric_pos (ha : 0 < A) (hM : 0 < M) (hm : 0 < m) :
    0 < geometric A M m := by
  have hh := constant_pos ha hm
  unfold geometric
  positivity

theorem fixed_pos (ha : 0 < A) (hM : 0 < M) (hm : 0 < m) (hb : 0 < B) (hd : 0 ≤ D)
    (hη : 0 < η) : 0 < fixed A M m B D η := by
  have h₁ := constant_pos ha hm
  have h₂ := Density.price_pos hη
  have h₃ := fee_pos ha
  have h₄ := tailFactor_pos ha hm
  unfold fixed
  positivity

private theorem combine {x y E : ℝ} (ht : 0 < t) (ha : 0 < A) (hM : 0 < M)
    (hm : 0 < m) (hb : 0 < B) (hd : 0 ≤ D) (hη : 0 < η)
    (ht' : t ≤ u) (hu : u ≤ 1)
    (hx : x ≤ constant A m*t^2 * (M*(1-log u) +
       2*(63*1+2*(3*D+3*tailFactor A m)) + 3*(√M*y)))
    (hy : y ≤ 4/A^2*(Density.price η + η*(fee A+3*E/t))) :
    x ≤ fixed A M m B D η*t^2*scaleLog t + geometric A M m *η*t*E := by
  have hc := constant_pos ha hm
  let L := 2*(63+2*(3*D+3*tailFactor A m)) +
    3*√M*(4/A^2)*(Density.price η+η*fee A)
  have hl : 0 ≤ L := by
    have := tailFactor_pos ha hm
    have := Density.price_pos hη
    have := fee_pos ha
    unfold L
    positivity
  have hs : 1 ≤ scaleLog t := le_add_of_nonneg_right
    (log_nonneg ((one_le_div ht).mpr (ht'.trans hu)))
  have hs' : 1-log u ≤ scaleLog t := by
    unfold scaleLog
    rw [one_div,log_inv]
    linarith only [log_le_log ht ht']
  have hh : M*(1-log u)+L ≤ (M+L+B)*scaleLog t := by
    linarith only [mul_le_mul_of_nonneg_left hs' hM.le,
      mul_le_mul_of_nonneg_left hs hl,mul_nonneg hb.le (zero_le_one.trans hs)]
  have he : x ≤ constant A m*t^2 * (M*(1-log u) + L) + geometric A M m *η*t*E := by
    refine hx.trans ?_
    have hw := mul_le_mul_of_nonneg_left hy
      (show 0 ≤ constant A m*t^2*(3*√M) by positivity)
    unfold L geometric
    field_simp at hw ⊢
    linarith only [mul_le_mul_of_nonneg_left hw (sqrt_nonneg M)]
  refine he.trans (add_le_add_left ?_ _)
  have hw := mul_le_mul_of_nonneg_left hh (show 0 ≤ constant A m*t^2 by positivity)
  exact hw.trans_eq (by unfold L fixed; ring)

theorem deficit_bound (h : Core e t u r) (g : Anchor f t u A m B R)
    (hρ : 60 ≤ ρ) (ht : t ≤ 1/100) (hm : A ≤ e.A (1+t)) (ha : A ≤ alpha e)
    (hM : 2 ≤ M) (hy : y e (101/100) ≤ M*t)
    (hd : 0 ≤ D) (hw : Inner.budget u (speed e t r) ≤ D*t) (hη : 0 < η) :
    deficit u (alpha f/alpha e) (speed e t r) (speed f t R) ≤
      fixed A M m B D η*t^2*scaleLog t + geometric A M m*η*t*excessPos e ρ := by
  have hp := h.pos
  have hM' : 0 < M := by linarith
  have h₀ : 1 < 1+t := by linarith
  have hc : (1+t)^6 ≤ 1+63*1*t :=
    (pow_six h₀.le (by linarith)).trans (by linarith)
  have he := Density.budget hp (by linarith) h.scale g.lapse h₀ (by linarith)
    le_rfl hm hc hη hρ
  have hl := price_pos hη
  have hh : alpha e-e.A (1+t) ≤ 1 :=
    (sub_le_self _ (e.A_pos h₀.le).le).trans (e.lapse_le_one (by norm_num : (1:ℝ) ≤ 101/100))
  have hi := he.trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (mul_le_of_le_one_right hl.le hh) _) (by positivity))
  have ht' := tailFactor_pos g.lapse g.coeff.1
  have hu := finite h g.core g.charge.toCharged g.lapse ha hM
    (hy.trans (mul_le_mul_of_nonneg_left g.start hM'.le)) g.coeff.1 g.coeff.2 g.initial
    zero_lt_one (by linarith)
    (show 0 ≤ 3*D+3*tailFactor A m by positivity)
    (fun _ hx => jac_difference h g.core hw g.mass hx) hM'.le
    (by linarith only [hy,y_pos f (by norm_num : (1:ℝ) < 101/100)])
  rw [max_self] at hu
  exact combine hp g.lapse hM' g.coeff.1 (zero_lt_one.trans_le g.large)
    hd hη g.start h.start.2 hu (by simpa only [one_mul] using hi)

end HawkingRadiation.Moment
