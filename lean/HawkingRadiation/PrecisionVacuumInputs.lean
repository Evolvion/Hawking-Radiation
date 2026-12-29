import HawkingRadiation.PrecisionVacuumMain
import HawkingRadiation.PrecisionGeometry
import HawkingRadiation.PrecisionArcData

/-! # Directed evaluation at the vacuum join

All coefficients of the polynomial correction are nonnegative. Evaluating
Horner's recurrence with directed rounding therefore supplies simultaneous
upper and lower bounds over the complete argument interval.
-/
open Set Real
noncomputable section

namespace HawkingRadiation.Precision.Harmonic
namespace Vacuum

open HawkingRadiation.Uniform.Warm HawkingRadiation.Finite.Precision

def hornerBox (X : Box) : List ℤ → Box
  | [] => (0,0)
  | a::p => plus (ratio unit a.natAbs 1) (times X (hornerBox X p))

theorem hornerBox_ok {X : Box} {y : ℝ} (hy : Encl X y) (p : List ℤ)
    (hp : ∀ a ∈ p, 0 ≤ a) : Encl (hornerBox X p) (Poly.horner y p) := by
  induction p with
  | nil => exact Encl.zero
  | cons a p ih =>
    have ha := hp a (by simp)
    have hh := Encl.one.scale a.natAbs (by decide : 0 < 1)
    rw [Nat.cast_one,one_mul,div_one,Nat.cast_natAbs,Int.cast_abs,
      abs_of_nonneg (by exact_mod_cast ha : (0:ℝ) ≤ a)] at hh
    exact hh.add (hy.mul (ih (fun b hb => hp b (List.mem_cons_of_mem _ hb))))

theorem join_x : x 0 ∈ Icc 2.79618346543490629 2.79618346543490650 := by
  have hh := root_close Finite.meanA_interval left
  change |x 0-root.atC 0| ≤ 1/10^16 at hh
  rw [root_start,abs_le] at hh
  constructor <;> linarith only [hh.1,hh.2]

theorem join_mu : muStar ∈ Icc 1.91654962196342292 1.91654962196342298 := by
  have hh := abs_le.mp (muStar_close Finite.meanA_interval)
  constructor <;> linarith only [hh.1,hh.2]

theorem join_r : Stability.radius 0 ∈ Icc 5.3590243636196434 5.3590243636196442 := by
  rw [r0_eq]
  exact ⟨le_trans (by norm_num) (mul_le_mul join_mu.1 join_x.1 (by norm_num) muStar_pos.le),
    (mul_le_mul join_mu.2 join_x.2 (xp left).le (by norm_num)).trans (by norm_num)⟩

def joinBox : Box := (71526064892488322*10^23,71526064892488328*10^23)

theorem join_box : Encl joinBox (2/x 0) := by
  rw [Encl,le_div_iff₀ (xp left),div_le_iff₀ (xp left)]
  norm_num [val,S,joinBox]
  constructor <;> linarith only [join_x.1,join_x.2]

theorem join_poly : F.eval (2/x 0) ∈ Icc 0.94367019467462475 0.94367019467462487 := by
  have hh := (hornerBox_ok join_box F.coeff (by decide +kernel)).scale 1
    (by decide : 0 < 10^28)
  rw [Nat.cast_one,mul_one,Nat.cast_pow,Nat.cast_ofNat] at hh
  have hb := certificate hh 94367019467462475000 94367019467462487000 (by decide +kernel)
  rw [Poly.eval,show F.digits = 28 by rfl]
  norm_num at hb ⊢
  exact hb

theorem join_log : log (Stability.radius 0) ∈ Icc 1.6787819368019950 1.6787819368019953 := by
  have hl := certificate (piLog_ok (by decide : 2*10^20 ≤ 267951218180982170000)
    (by decide)) 167878193680199500000 167878193680199530000 (by decide +kernel)
  have hu := certificate (piLog_ok (by decide : 2*10^20 ≤ 267951218180982210000)
    (by decide)) 167878193680199500000 167878193680199530000 (by decide +kernel)
  have h := join_r
  have hp := lt_trans (by norm_num : (0:ℝ) < 2) (radius_pos left)
  norm_num at hl hu h ⊢
  exact ⟨hl.1.trans (log_le_log (by norm_num) h.1),
    (log_le_log hp h.2).trans hu.2⟩

end Vacuum

theorem F_at_join : |F.eval (2/x 0) - 0.94367019467462481| ≤ 1 / 10^16 := by
  rw [abs_le]
  constructor <;> linarith only [Vacuum.join_poly.1,Vacuum.join_poly.2]

end HawkingRadiation.Precision.Harmonic
