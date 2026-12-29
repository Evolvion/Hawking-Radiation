import HawkingRadiation.PackInverse
import HawkingRadiation.SignPoint

/-! # The signed matching variation as a certified frequency polynomial -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open WaveCert Response.Endpoint
open scoped ComplexConjugate

set_option exponentiation.threshold 4096
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

def projectedCheck (q r : PairCode) (a : ℤ) : Bool :=
  let v := q.square*q.square*spread a + ((2*unit^5 : ℕ) : ℤ)*q.mix r
  fitsInput a && decide (costAbs base 256 a ≤ 1000*unit) &&
    decide (costAbs wide 512 r.square ≤ 250^2*unit^4) &&
    clip wideBits 1280 (2^938) v == v

variable {q r : PairCode} {x v k : ℝ} {a b : ℤ} {W G : ℂ}

theorem projected_residual (hq : q.Valid x W) (hr : r.Valid x G)
    (ha : Entry a 256 x v) (hx : |x| ≤ 1) (ht : projectedCheck q r a) :
    |‖W‖^4 * v + 2*(conj W*G).re| ≤ 1/10^16 := by
  simp only [projectedCheck,Bool.and_eq_true,beq_iff_eq] at ht
  have hh := ((hq.square.mul hq.square).mul (ha.wide le_rfl)).add
    ((Wide.const (2*unit^5) x).mul (hq.mix hr))
  have he := hh.certify (by decide +kernel : _ + 2^938 < wide) (by decide +kernel)
    hx ht.2
  push_cast at he
  rw [show (unit:ℝ)^4*‖W‖^2 * ((unit:ℝ)^4*‖W‖^2) * (unit*v) +
      (2*(unit:ℝ)^5)*((unit:ℝ)^4*(conj W*G).re) =
    (unit:ℝ)^9*(‖W‖^4*v + 2*(conj W*G).re) by ring,abs_mul,abs_of_pos (pow_pos unit_pos 9)] at he
  apply le_of_mul_le_mul_left _ (pow_pos unit_pos 9)
  exact he.trans (by norm_num [unit])

theorem change_bound (hr : r.Valid x G) (hx : |x| ≤ 1) (ht : projectedCheck q r a) :
    ‖G‖ ≤ 250 := by
  simp only [projectedCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  have he := hr.square.sum_le (by decide +kernel) hx ht.1.2
  have hh : ‖G‖^2 ≤ (250:ℝ)^2 := by
    refine le_of_mul_le_mul_left ?_ (pow_pos unit_pos 4)
    refine le_trans (le_abs_self _) (he.trans ?_)
    push_cast
    exact le_of_eq (by ring)
  nlinarith only [hh]

theorem projected_fit (hq : q.Valid x W) (hr : r.Valid x G)
    (ha : Entry a 256 x v) (hx : |x| ≤ 1) (hw : 1/3 ≤ ‖W‖)
    (ht : projectedCheck q r a) : |projected W G - v| ≤ 1/10^12 := by
  have he := projected_residual hq hr ha hx ht
  have hw' := pow_le_pow_left₀ (by norm_num) hw 4
  have hp : 0 < ‖W‖^4 := by linarith
  rw [projected_eq,div_sub' hp.ne',abs_div,abs_of_pos hp,div_le_iff₀ hp]
  rw [show -2 * (conj W * G).re - ‖W‖^4*v =
    -(‖W‖^4*v + 2*(conj W*G).re) by ring,abs_neg]
  exact he.trans (by linarith)

def changeCode (c t y u : State) := (product t y).plus (product c u)

theorem signed_fit {c t y u : State} {n : ℕ} (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hk : 0 < k) (hm : Schwarzschild.Matched k x n c t y u (8/10^13) (5/10^10))
    (hi : inverseCheck (product c y) b)
    (h : projectedCheck (product c y) (changeCode c t y u) a) :
    ∃ v, Entry a 256 x v ∧ |v| ≤ 1000 ∧
      |spectral k - weight k * v| ≤ weight k * (2/10^7) := by
  have ht := h
  simp only [projectedCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  obtain ⟨v,hv⟩ := input ht.1.1.1 x
  refine ⟨v,hv,by simpa using hv.sum_le (k := 1000) hx ht.1.1.2,hm.pointwise hk ?_⟩
  intro C T Y U hc ht' hy hu
  have hq := (PairCode.product_ok hn hc hy).up
  have hr := (PairCode.product_ok hn ht' hy).plus (PairCode.product_ok hn hc hu)
  obtain ⟨_,_,_,hw,_⟩ := inverse_certified hq hx hi
  have hw' : 1/3 ≤ ‖dot C Y‖ := by linarith
  exact ⟨hw',change_bound hr hx h,projected_fit hq hr hv hx hw' h⟩

end HawkingRadiation.Pack
