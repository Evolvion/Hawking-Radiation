import HawkingRadiation.PackRate

/-! # Uniform remainder test for a forced wave equation -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

def width (n : ℕ) (z : ℤ) : ℕ :=
  if z.natAbs >>> (bits*(n+1)*64) == 0 then 64 else 224

theorem width_upper (n : ℕ) (z : ℤ) : width n z ≤ 224 := by
  unfold width
  split <;> decide

/-- The mask tests the whole power basis on the rectangle at once.
The test does not sample the differential equation. -/
def checkError (n : ℕ) (z : ℤ) : Bool :=
  if z == 0 then true else clip bits ((n+1)*width n z) (2^145) z == z

def component (n : ℕ) (a b c f : ℤ) (p q u : Curve) : Bool :=
  checkError n (a*p.diff - b*q.full + c*p.full - f*u.full)

variable {n : ℕ} {a b c f p q u : Bi} {x y : ℝ}

theorem checked_error {M : ℕ} {e : Bi} (he : Grid e (n+1) 224 M)
    (hn : n ≤ 128) (hb : M + 2^145 < base)
    (h : checkError n (stamp base (n+1) e))
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y e| ≤ (unit : ℝ)^2 / 10^19 := by
  by_cases hz : stamp base (n+1) e = 0
  · have hh := he.smallZero (radix_gt bits_pos) (show M < base by omega) hz
    rw [hh,map_zero,abs_zero]
    positivity
  have ht : clip bits ((n+1)*width n (stamp base (n+1) e)) (2^145)
      (stamp base (n+1) e) = stamp base (n+1) e := by
    unfold checkError at h
    split at h
    next heq => exact (hz (beq_iff_eq.mp heq)).elim
    next => exact beq_iff_eq.mp h
  have hh := he.checked bits_pos (Nat.succ_pos _) (by decide +kernel) hb ht
  apply ((hh.weaken le_rfl (width_upper _ _) le_rfl).estimate hx hy).trans
  have hl : (↑(n+1) : ℝ) ≤ 129 := by exact_mod_cast (show n+1 ≤ 129 by omega)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity))
    (by positivity : 0 ≤ (↑(224:ℕ) : ℝ))).trans ?_
  norm_num [unit]

theorem Grid.inn (h : Grid p n 128 limit) :
    Grid p n 128 (128*limit) :=
  h.weaken le_rfl le_rfl (Nat.le_mul_of_pos_left limit (by decide))

theorem Grid.speed (h : Grid p n 128 limit) :
    Grid (derivative p) n 128 (128*limit) :=
  h.deriv.weaken le_rfl (by decide) le_rfl

theorem scalar_error (hn : n ≤ 128)
    (ha : Grid a 2 96 limit) (hb : Grid b 2 96 limit)
    (hc : Grid c 2 96 limit) (hf : Grid f 2 96 limit)
    (hp : Grid p n 128 limit) (hq : Grid q n 128 limit) (hu : Grid u n 128 limit)
    (ht : checkError n (stamp base (n+1) (a*derivative p - b*q + c*p - f*u)))
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    |value x y a * value x y (derivative p) - value x y b * value x y q +
      value x y c * value x y p - value x y f * value x y u| ≤ (unit : ℝ)^2 / 10^19 := by
  simp only [← map_mul,← map_add,← map_sub]
  have hs := (((ha.mul hp.speed).sub (hb.mul hq.inn)).add (hc.mul hp.inn)).sub (hf.mul hu.inn)
  simp only [max_self] at hs
  apply checked_error (hs.weaken (by omega : 2+n-1 ≤ n+1) (by decide : 96+128-1 ≤ 224)
    le_rfl) hn _ ht hx hy
  have hl : (96+128)*((2+n)*limit*(128*limit)) ≤ 224*(130*limit*(128*limit)) := by
    gcongr; omega
  apply lt_of_le_of_lt _ (show (224*(130*limit*(128*limit)))*4 + 2^145 < base by decide +kernel)
  omega

end HawkingRadiation.Pack
