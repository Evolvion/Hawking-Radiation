import HawkingRadiation.ColdWallCheckerLow

/-! # Quadratic disk loss and radical-free evaluation -/

open Real Set
namespace HawkingRadiation.Uniform.ColdWall.Checker
open ColdBox

open Warm

noncomputable def rho (x : ℝ) := min 1 (0.41+0.82*x^2)

theorem radical {x T H q K rhs ρ : ℝ}
    (hu : (ρ*T^2+H*(q+ρ*H*x^2/2))*K^2 ≤ rhs)
    (hv : (H*K^2)^2*(x^2*ρ^2*T^2+(q+ρ*H*x^2/2)^2) ≤
      (rhs-(ρ*T^2+H*(q+ρ*H*x^2/2))*K^2)^2) :
    Q x T H q ρ*K^2 ≤ rhs := by
  let d := x^2*ρ^2*T^2+(q+ρ*H*x^2/2)^2
  have hh : H*K^2*√d ≤ rhs-(ρ*T^2+H*(q+ρ*H*x^2/2))*K^2 := by
    refine le_of_sq_le_sq ?_ (sub_nonneg.mpr hu)
    rw [mul_pow,sq_sqrt (by unfold d; positivity)]
    exact hv
  unfold Q
  unfold d at hh
  linarith only [hh]

theorem budget_ok {X W G J U Y : Box} {x T H q K rhs : ℝ}
    (hx : Encl X x) (hT : Encl W T) (hH : Encl G H) (hq : Encl J q)
    (hK : Encl U K) (hr : Encl Y rhs) (he : budget X W G J U Y = true) :
    Q x T H q (rho x)*K^2 ≤ rhs := by
  have hρ : Encl (minB unit (plus (exactNat 410000) (ratio (sqB X) 82 100))) (rho x) := by
    refine min_ok Encl.one ?_
    have hh := (micro 410000).add ((sq_ok hx).scale 82 (by decide : 0 < 100))
    convert! hh using 1
    unfold val
    push_cast
    ring
  have hs := hq.add (((hρ.mul hH).mul (sq_ok hx)).scale 1 (by decide : 0 < 2))
  simp only [Nat.cast_one,Nat.cast_ofNat,mul_one] at hs
  have hd := (((sq_ok hx).mul (sq_ok hρ)).mul (sq_ok hT)).add (sq_ok hs)
  have hc := ((hρ.mul (sq_ok hT)).add (hH.mul hs)).mul (sq_ok hK)
  simp only [budget,Bool.and_eq_true] at he
  have hu := test_le hc hr he.1
  have hv := test_le ((sq_ok (hH.mul (sq_ok hK))).mul hd) (sq_ok (hr.sub hc hu)) he.2
  exact radical hu hv

end HawkingRadiation.Uniform.ColdWall.Checker
