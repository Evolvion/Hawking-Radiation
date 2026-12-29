import HawkingRadiation.TransitionRatios

/-! # Mixed incident amplitude at a variable cut -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

/-- The outgoing wave and the horizon wave can have different propagation speeds. -/
def mixed (P : Solution g k (Ioi t)) (Y : Solution h k (Ioi t)) (r : ℝ) :=
  rightWave P r * leftWave Y r - leftWave P r * rightWave Y r

def value (P : Solution g k (Ioi t)) (Y : Solution h k (Ioi t)) (r : ℝ) :=
  1 / (4*k^2*‖mixed P Y r‖^2)

def transmission (k t : ℝ) (p q : ℂ) :=
  (1-‖p‖^2)*(1-‖q‖^2)/(4*k^2*t^2*‖1-p*q‖^2)

theorem product_lt {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : ‖p*q‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hp.le).trans_lt hq

theorem denom_ne {p q : ℂ} (hp : ‖p‖ < 1) (hq : ‖q‖ < 1) : 1 - p*q ≠ 0 := by
  intro he
  have hh := product_lt hp hq
  rw [← sub_eq_zero.mp he,norm_one] at hh
  exact lt_irrefl _ hh

theorem mixed_lower (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hr : t < r) :
    t ≤ ‖mixed P Y r‖ := by
  let a := ‖rightWave P r‖
  let b := ‖leftWave P r‖
  let c := ‖leftWave Y r‖
  let d := ‖rightWave Y r‖
  have h₀ : a^2-b^2=1 := outer_flux ho ht hr
  have h₁ : c^2-d^2=t^2 := inner_flux hi ht hr
  have hp : b ≤ a := wave_flux P ho ht.le hr
  have hq : d ≤ c := by
    have hc : 0 ≤ c := norm_nonneg _
    have hd : 0 ≤ d := norm_nonneg _
    nlinarith
  have hs : 0 ≤ a*c-b*d :=
    sub_nonneg.mpr (mul_le_mul hp hq (norm_nonneg _) (norm_nonneg _))
  have hu : (a*c-b*d)^2 = t^2+(a*d-b*c)^2 := by
    rw [← h₁]
    linear_combination (c^2-d^2)*h₀
  have hz : t ≤ a*c-b*d := by nlinarith [sq_nonneg (a*d-b*c)]
  have he := norm_sub_norm_le (rightWave P r * leftWave Y r) (leftWave P r * rightWave Y r)
  rw [norm_mul,norm_mul] at he
  exact hz.trans he

theorem mixed_ne (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hr : t < r) :
    mixed P Y r ≠ 0 := norm_pos_iff.mp (ht.trans_le (mixed_lower ho hi ht hr))

theorem value_bounds (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hk : 0 < k)
    (hr : t < r) : value P Y r ∈ Ioc (0:ℝ) (1/(4*k^2*t^2)) := by
  have hh := mixed_lower ho hi ht hr
  have hp := ht.trans_le hh
  unfold value
  exact ⟨by positivity, one_div_le_one_div_of_le (by positivity) (by gcongr)⟩

theorem value_eq (ht : 0 < t) (hk : 0 < k) (P Q : Solution g k (Ioi t)) (r : ℝ) :
    value P Q r = P.D Q r := by
  rw [value, Solution.D, Solution.transmission, wave_incident P Q hk, Complex.normSq_eq_norm_sq]
  unfold mixed
  field_simp

theorem mixed_factor (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hr : t < r) :
    mixed P Y r = rightWave P r * leftWave Y r * (1-outerRatio P r*innerRatio Y r) := by
  have hp := norm_pos_iff.mp (zero_lt_one.trans_le (outer_size ho ht hr))
  have hq := norm_pos_iff.mp (ht.trans_le (inner_size hi ht hr).1)
  unfold mixed outerRatio innerRatio
  field_simp

theorem value_ratio (ho : Outgoing P) (hi : Incoming Y) (ht : 0 < t) (hk : 0 < k)
    (hr : t < r) : value P Y r = transmission k t (outerRatio P r) (innerRatio Y r) := by
  have hp := zero_lt_one.trans_le (outer_size ho ht hr)
  have hq := ht.trans_le (inner_size hi ht hr).1
  have he : 1-‖outerRatio P r‖^2 = 1/‖rightWave P r‖^2 := by
    rw [outerRatio,norm_div,div_pow]
    field_simp
    linarith [outer_flux ho ht hr]
  have hf : 1-‖innerRatio Y r‖^2 = t^2/‖leftWave Y r‖^2 := by
    rw [innerRatio,norm_div,div_pow]
    field_simp
    linarith [inner_flux hi ht hr]
  rw [transmission,he,hf,value,mixed_factor ho hi ht hr,norm_mul,norm_mul]
  field_simp

end HawkingRadiation.Response
