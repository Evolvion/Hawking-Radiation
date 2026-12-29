import HawkingRadiation.WaveCertBounds

/-! # Conditions on the radial speed needed by the low-frequency wall -/

open Set
namespace HawkingRadiation.WaveCert

structure ColdSpeed (g : ℝ → ℝ) (t : ℝ) : Prop where
  near : ∀ r ∈ Icc (21/20:ℝ) 50, 1/500 ≤ g (t*r)
  far : ∀ r : ℝ, 50 ≤ r → 19/20 ≤ g (t*r)
  small : ∀ {k x : ℝ}, 0 < k → t*k ≤ 1/1000000 → k*x = 1/2 → Transfer.tail g x / k ≤ 1/1000

end HawkingRadiation.WaveCert
