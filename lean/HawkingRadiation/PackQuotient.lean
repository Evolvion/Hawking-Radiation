import HawkingRadiation.PackInverse

/-! # Proposals for division of matching polynomials

This is a truncated Newton iteration on formal power series. Only the
independently checked product residual enters the proof. -/
namespace HawkingRadiation.Pack

namespace Quotient

def shrink (n : ℕ) (z : ℤ) : ℤ :=
  let rep := ones wide n
  let off := rep * 2^150
  let mask := rep * (2^151 - 1)
  let a := ((z.natAbs + (off <<< 560)) >>> 560) &&& mask
  let t := (↑a:ℤ) - ↑off
  if z < 0 then -t else t

def iterate (q : ℤ) : ℕ → ℤ
  | 0 => ((unit:ℤ)^5)/(low wide q)
  | j+1 =>
    let u := iterate q j
    shrink (2^(j+1)) (u*(2*(unit:ℤ)^5 - q*u))

def reciprocal (q : PairCode) : ℤ := recode wide base 256 (iterate q.square 8)

def change (q r : PairCode) (a : ℤ) : ℤ :=
  let p := spread a
  recode wide base 256 (shrink 256 (-2*q.mix r*p*p))

end Quotient
end HawkingRadiation.Pack
