import HawkingRadiation.InnerEdge

/-! # Exact projected denominator and band estimates -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density

variable {e : Exterior} {t u k ρ π₀ q δ D N : ℝ} {M : ℂ} {r : ℝ → ℝ}

def phaseCost (ρ π₀ t k : ℝ) (e : Exterior) :=
  whole ρ t (startTime ρ π₀ t e) k (path ρ π₀ t e)
    (speed e t (path ρ π₀ t e)) (harmonic ρ π₀ e)

def cost (e : Exterior) (t u ρ π₀ k : ℝ) (r : ℝ → ℝ) :=
  whole ρ t u k r (speed e t r) (harmonic ρ π₀ e)

def powerError (e : Exterior) (t u ρ π₀ k D N : ℝ) (r : ℝ → ℝ) :=
  D - N - cost e t u ρ π₀ k r

def majorant (q k : ℝ) := 10^6*q^40*(1+1/k^2)

structure Ready (p : Projected e t k ρ D N M) (u π₀ q δ : ℝ) (r : ℝ → ℝ) : Prop
    extends Setup e t u k ρ π₀ (M.re/ρ^2) q δ r where
  Nbound : N ≤ q
  Nerror : |N-1| ≤ q*t*(k+1/k^2)

namespace Projected
variable (p : Projected e t k ρ D N M)

def correction (u π₀ : ℝ) (r : ℝ → ℝ) :=
  1-p.d-cost e t u ρ π₀ k r

def rem (u π₀ : ℝ) (r : ℝ → ℝ) :=
  p.row.mainError u r (speed e t r) (M.re/ρ^2-k*t*π₀) +
    (p.row.edgeCost - edge ρ t k (harmonic ρ π₀ e)) -
    M.re^2 - 2*k^2*t^2*N - p.J

theorem error_eq (hρ : 1 < ρ) (u π₀ : ℝ) (r : ℝ → ℝ) :
    powerError e t u ρ π₀ k D N r =
      D*p.correction u π₀ r + (N-1 + D*(1-p.d))*cost e t u ρ π₀ k r := by
  have he := (eq_div_iff (p.d_pos hρ).ne').mp p.formula
  unfold powerError correction
  linear_combination (1+cost e t u ρ π₀ k r) * he

end Projected

namespace Ready

variable {p : Projected e t k ρ D N M}
variable (h : Ready p u π₀ q δ r)
include h

theorem Dbound : D ∈ Ioc 0 (q^5) := by
  have hp := h.pos
  have hρ : 1 < ρ := by linarith only [h.wall]
  have hw := zero_lt_one.trans hρ
  refine ⟨p.formula.symm ▸ div_pos p.pos (p.d_pos hρ),(p.upper hρ).trans ?_⟩
  rw [show q^5=q^4*q by ring]
  exact mul_le_mul (pow_le_pow_left₀ hw.le h.limit 4) h.Nbound p.pos.le (by positivity)

theorem split : p.correction u π₀ r = p.rem u π₀ r +
    p.row.shiftError u r (speed e t r) (M.re/ρ^2-k*t*π₀) := by
  have he := h.balance p.row p.limit
  rw [p.station (by linarith only [h.wall])] at he
  unfold Projected.correction Projected.rem cost whole
  linarith only [he,p.exact]

theorem real : M.re^2 ≤ 9*q^8*t^2 := by
  have hp := h.pos
  have ht := h.core.pos
  have hρ : 0 < ρ := by linarith only [h.wall]
  have hm := h.initial_bound
  rw [abs_div,abs_of_nonneg (sq_nonneg ρ),div_le_iff₀ (by positivity)] at hm
  have hz : |M.re| ≤ 3*q^2*t*q^2 :=
    hm.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ.le h.limit 2) (by positivity))
  have hh := pow_le_pow_left₀ (abs_nonneg _) hz 2
  rw [sq_abs] at hh
  exact hh.trans_eq (by ring)

theorem imag : p.J ≤ q^10*t^4 := by
  have hp := h.pos
  have ht := h.core.pos
  have hρ : 0 < ρ := by linarith only [h.wall]
  have hk := h.freq.1
  have hn := p.pos
  apply p.tail.2.trans
  rw [p.imaginary]
  have hu : ((k*(t*ρ))^2*N)^2 ≤ ((q*(t*q))^2*q)^2 := by
    gcongr; exact h.freq.2; exact h.limit; exact h.Nbound
  exact hu.trans_eq (by ring)

theorem rem_bound : |p.rem u π₀ r| ≤ 13000*q^18*t^2 := by
  have hp := h.pos
  have ht := h.core.pos
  have hn := p.pos
  have hk := h.freq.1
  have hi : 2*k^2*t^2*N ≤ 2*q^2*t^2*q := by gcongr; exact h.freq.2; exact h.Nbound
  have hh := h.edge_error p.row
  have hg := mul_le_mul_of_nonneg_left (add_le_add h.cold h.rate.2) (show 0 ≤ q^18*t^2 by positivity)
  have he (n : ℕ) (hn : n ≤ 18) := mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ h.one hn) (sq_nonneg t)
  have hv := h.main_bound p.row
  have hj : q^10*t^4 ≤ q^10*t^2 := mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one ht.le h.cold (by norm_num)) (by positivity)
  unfold Projected.rem
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hh).1,
    (abs_le.mp hh).2,hg,hi,h.real,h.imag,hj,p.tail.1,sq_nonneg M.re,
    show 0 ≤ 2*k^2*t^2*N by positivity,he 15 (by norm_num),he 8 (by norm_num),
    he 3 (by norm_num),he 10 (by norm_num),show 0 ≤ q^18*t^2 by positivity]

theorem shift_bound :
    |p.row.shiftError u r (speed e t r) (M.re/ρ^2-k*t*π₀)| ≤
      40*q^6*t*(t+δ)*first u (speed e t r) := by
  have hp := h.pos
  have ht := h.core.pos
  have hd := h.rate.1
  apply (h.toSetup.shift_bound p.row).trans
  apply mul_le_mul_of_nonneg_right _ (first_nonneg h.core)
  have hi := mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by norm_num : (3:ℕ) ≠ 0))
    (mul_nonneg ht.le hd)
  have hg : |M.re/ρ^2-k*t*π₀| ≤ q^3*t*(t+δ) := by linarith only [hi,h.offset]
  exact (mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ 40*q^3)).trans_eq (by ring)

theorem denominator : |1-p.d| ≤ 14000*q^18*t := by
  have ht := h.core.pos
  have hp := h.pos
  have hg := first_bound h.core zero_lt_one
  have hr : first u (speed e t r) ≤ 2 := by linarith only [hg,h.cost,h.small]
  have hw : |p.row.shiftError u r (speed e t r) (M.re/ρ^2-k*t*π₀)| ≤
      40*q^6*t*2*2 := h.shift_bound.trans (by
        have := h.rate.1
        gcongr; · exact first_nonneg h.core
        · linarith only [h.cold,h.rate.2])
  have he := h.split
  unfold Projected.correction cost at he
  rw [abs_le]
  constructor <;> linarith only [he,(abs_le.mp hw).1,(abs_le.mp hw).2,
    (abs_le.mp h.rem_bound).1,(abs_le.mp h.rem_bound).2,h.whole_bound.1,h.whole_bound.2,
    mul_le_mul_of_nonneg_left h.cold (show 0 ≤ q^18*t by positivity),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 6 ≤ 18)) ht.le,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 10 ≤ 18)) ht.le,
    show 0 ≤ q^18*t by positivity]

theorem wave_bound : |D-1| ≤ 15000*q^23*t*(1+1/k^2) := by
  have ht := h.core.pos
  have hp := h.pos
  have hk := h.freq.1
  have hρ : 1 < ρ := by linarith only [h.wall]
  have he := (eq_div_iff (p.d_pos hρ).ne').mp p.formula
  rw [show D-1 = (N-1)+D*(1-p.d) by linarith only [he]]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_pos h.Dbound.1]
  have hi := mul_le_mul h.Dbound.2 h.denominator (abs_nonneg _) (by positivity)
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 2 ≤ 23)) ht.le
  have hw := mul_le_mul_of_nonneg_right (le_self_pow₀ h.one (by norm_num : (23:ℕ) ≠ 0))
    (show 0 ≤ t*(1/k^2) by positivity)
  linarith only [h.Nerror,hi,hv,hw,mul_le_mul_of_nonneg_left h.freq.2 (mul_pos hp ht).le,
    show 0 ≤ q^23*t*(1/k^2) by positivity,show 0 ≤ q^23*t by positivity]

theorem pointwise :
    |powerError e t u ρ π₀ k D N r -
      D*p.row.shiftError u r (speed e t r) (M.re/ρ^2-k*t*π₀)| ≤
      400000*q^33*(1+1/k^2)*t^2 := by
  have ht := h.core.pos
  have hp := h.pos
  have hk := h.freq.1
  have hρ : 1 < ρ := by linarith only [h.wall]
  have he := (eq_div_iff (p.d_pos hρ).ne').mp p.formula
  have hx : powerError e t u ρ π₀ k D N r -
      D*p.row.shiftError u r (speed e t r) (M.re/ρ^2-k*t*π₀) =
      D*p.rem u π₀ r + (D-1)*cost e t u ρ π₀ k r := by
    rw [p.error_eq hρ,h.split,show N-1+D*(1-p.d) = D-1 by linarith only [he]]
    ring
  rw [hx]
  apply (abs_add_le ..).trans
  have hc : cost e t u ρ π₀ k r ∈ Icc 0 (21*q^10*t) := h.whole_bound
  rw [abs_mul,abs_mul,abs_of_pos h.Dbound.1,abs_of_nonneg hc.1]
  have hi := mul_le_mul h.Dbound.2 h.rem_bound (abs_nonneg _) (by positivity)
  have hv := mul_le_mul h.wave_bound hc.2 hc.1 (by positivity)
  linarith only [hi,hv,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 23 ≤ 33)) (sq_nonneg t),
    show 0 ≤ q^33*t^2*(1/k^2) by positivity,show 0 ≤ q^33*t^2 by positivity]

theorem bound :
    |powerError e t u ρ π₀ k D N r| ≤
      majorant q k * (t^2 + t*(t+δ)*first u (speed e t r)) := by
  have ht := h.core.pos
  have hp := h.pos
  have hk := h.freq.1
  have hd := h.rate.1
  have hx := first_nonneg h.core
  have hg := mul_le_mul h.Dbound.2 h.shift_bound (abs_nonneg _) (by positivity)
  have hm := abs_sub_le (powerError e t u ρ π₀ k D N r)
    (D*p.row.shiftError u r (speed e t r) (M.re/ρ^2-k*t*π₀)) 0
  rw [sub_zero,sub_zero,abs_mul,abs_of_pos h.Dbound.1] at hm
  let a := t*(t+δ)*first u (speed e t r)
  have ha : 0 ≤ a := by unfold a; positivity
  have hi := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 11 ≤ 40)) ha
  have hv := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 33 ≤ 40))
    (show 0 ≤ (1+1/k^2)*t^2 by positivity)
  have hw := show 0 ≤ q^40*a*(1/k^2) by positivity
  have hz := show 0 ≤ q^40*a by positivity
  unfold a at hi hw hz
  unfold majorant
  linarith only [h.pointwise,hg,hm,hi,hv,hw,hz,show 0 ≤ q^40*(1+1/k^2)*t^2 by positivity]

end Ready

theorem Ready.lower {p : Projected e t k ρ D N M}
    (h : Ready p u 0 q δ r) (hm : -(q^3*t^2) ≤ M.re/ρ^2) :
    -(majorant q k*t^2) ≤ powerError e t u ρ 0 k D N r := by
  have ht := h.core.pos
  have hp := h.pos
  have hk := h.freq.1
  have hh := mul_le_mul_of_nonneg_left (h.toSetup.shift_lower p.row hm) h.Dbound.1.le
  have he := mul_le_mul_of_nonneg_right h.Dbound.2 (show 0 ≤ q^15*t^2 by positivity)
  unfold majorant
  linarith only [hh,he,(abs_le.mp h.pointwise).1,
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 20 ≤ 40)) (sq_nonneg t),
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.one (by norm_num : 33 ≤ 40))
      (show 0 ≤ (1+1/k^2)*t^2 by positivity),show 0 ≤ q^40*t^2*(1/k^2) by positivity,
    show 0 ≤ q^40*t^2 by positivity]

end HawkingRadiation.Inner
