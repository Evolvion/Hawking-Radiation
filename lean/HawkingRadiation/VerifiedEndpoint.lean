import HawkingRadiation.PackEndpoint
import HawkingRadiation.Bands.Endpoint

/-! # The strict endpoint sign and its variational consequences -/

open Set
noncomputable section
namespace HawkingRadiation.Verified
open Response Response.Endpoint Pack

set_option maxRecDepth 8192
set_option exponentiation.threshold 4096

theorem endpoint_band : band ≤ -27/1000000 :=
  endpoint_bound Bands.endpoint (by decide +kernel)

theorem negative : lapsePrice 1 radius < 0 := negative_of_band endpoint_band

theorem descent {a b : ℝ} (ha : 1 < a) (hab : a < b) (hs : radius ∈ Icc a b) :
    ∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1, ∀ η : ℝ, 0 < η →
      ∃ e : Exterior, Layer.Smooth e ∧ e.asymptotic ∧ Localized e a b ∧ e.τ = τ ∧
        0 < size e a b ∧ size e a b < η ∧ sphericalPower e < Charged.power τ :=
  descent_of_band endpoint_band ha hab hs

theorem exclusion :
    (∃ c ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo c 1,
      classPower Exterior.asymptotic sphericalPower τ < Charged.power τ) ∧
    classPower Exterior.asymptotic sphericalPower 1 = Charged.power 1 :=
  exclusion_of_band endpoint_band

theorem no_threshold :
    ¬ ∃ d ∈ Ioo (0:ℝ) 1, ∀ τ ∈ Ioo d 1,
      Charged.power τ ≤ classPower Exterior.asymptotic sphericalPower τ :=
  Response.Endpoint.no_threshold endpoint_band

end HawkingRadiation.Verified
