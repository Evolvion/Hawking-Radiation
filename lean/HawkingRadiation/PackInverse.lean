import HawkingRadiation.PackProduct
import HawkingRadiation.WaveCertMatch

/-! # A polynomial certificate for the inverse squared matching modulus -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open WaveCert

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- This witness must approximate the reciprocal on the whole
interval, including any off-center minimum of the denominator. -/
def inverseCheck (q : PairCode) (a : ℤ) : Bool :=
  let v := q.square * spread a - ((unit^5 : ℕ) : ℤ)
  fitsInput a && decide (costAbs base 256 a ≤ 8*unit) &&
    clip wideBits 768 (2^490) v == v

variable {q : PairCode} {x v M : ℝ} {a : ℤ} {W : ℂ}

theorem inverse_residual (hq : q.Valid x W) (ha : Entry a 256 x v) (hx : |x| ≤ 1)
    (ht : clip wideBits 768 (2^490) (q.square*spread a - ((unit^5:ℕ):ℤ)) =
      q.square*spread a - ((unit^5:ℕ):ℤ)) : |‖W‖^2 * v - 1| ≤ 1/10^16 := by
  have hh := (hq.square.mul (ha.wide le_rfl)).sub (Wide.const (unit^5) x)
  have he := hh.certify (by decide +kernel : _ + 2^490 < wide) (by decide +kernel)
    hx ht
  rw [Nat.cast_pow,show (unit:ℝ)^4*‖W‖^2*(unit*v) - (unit:ℝ)^5 =
    (unit:ℝ)^5*(‖W‖^2*v-1) by ring,abs_mul,abs_of_pos (pow_pos unit_pos 5)] at he
  apply le_of_mul_le_mul_left _ (pow_pos unit_pos 5)
  exact he.trans (by norm_num [unit])

theorem inverse_certified (hq : q.Valid x W) (hx : |x| ≤ 1) (h : inverseCheck q a) :
    ∃ v, Entry a 256 x v ∧ |v| ≤ 8 ∧ 7/20 ≤ ‖W‖ ∧
      |1/‖W‖^2 - v| ≤ 1/10^15 := by
  simp only [inverseCheck,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨v,hv⟩ := input h.1.1 x
  have hb : |v| ≤ 8 := by simpa using hv.sum_le (k := 8) hx h.1.2
  have he := inverse_residual hq hv hx h.2
  have h₁ : 123/1000 ≤ ‖W‖^2 := by
    linarith only [(abs_le.mp he).1,mul_le_mul_of_nonneg_left (abs_le.mp hb).2 (sq_nonneg ‖W‖)]
  have hw : 7/20 ≤ ‖W‖ := by nlinarith only [h₁,norm_nonneg W]
  refine ⟨v,hv,hb,hw,?_⟩
  have hpos : 0 < ‖W‖^2 := by linarith
  rw [div_sub' hpos.ne',abs_div,abs_of_pos hpos,div_le_iff₀ hpos,abs_sub_comm]
  exact he.trans (by linarith)

theorem power_fit {c u : State} {C U : Vec} {n : ℕ} (hn : n ≤ 128)
    (hc : c.Valid n x C) (hu : u.Valid n x U)
    (hx : |x| ≤ 1) (hm : |M-‖dot C U‖| ≤ 1/10^11)
    (h : inverseCheck (product c u) a) :
    ∃ v, Entry a 256 x v ∧ |v| ≤ 8 ∧ |1/M^2 - v| ≤ 5/10^10 := by
  obtain ⟨v,hv,hb,hw,hi⟩ := inverse_certified (PairCode.product_ok hn hc hu).up hx h
  refine ⟨v,hv,hb,(abs_sub_le _ (1/‖dot C U‖^2) _).trans ?_⟩
  have ht := inv_sq_error (u := M) (v := ‖dot C U‖)
    (by norm_num : (0:ℝ) < 345/1000) (by linarith [(abs_le.mp hm).1]) (by linarith)
  refine (add_le_add ht hi).trans ?_
  apply le_trans (b := 2 * (1/10^11) / (345/1000:ℝ)^3 + 1/10^15)
  · gcongr
  norm_num

end HawkingRadiation.Pack
