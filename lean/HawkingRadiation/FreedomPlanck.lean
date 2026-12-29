import HawkingRadiation.FreedomTransmission

/-! # A uniform bound under the change in Hawking temperature -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

variable {g f : ℝ → ℝ} {a s t k C : ℝ}

variable {u R b L : ℝ} {e : Exterior}

def bonus (L u : ℝ) := 1+2*L*u*(u+√u)

theorem weight_change (hu : 0 < u) (hk : 0 < k) (hc : 0 < C) (hL : 0 ≤ L)
    (he : |C-1| ≤ L*u^2) (hs : L*u*√u ≤ 1/2) (hl : k*√u ≤ 1) :
    weight k ≤ (bonus L u/C^3)*weight (C*k) := by
  let d := L*u^2*k
  have hd : 0 ≤ d := by unfold d; positivity
  have hj : d ≤ L*u*√u := by
    have hh := mul_le_mul_of_nonneg_left hl (show 0 ≤ L*u*√u by positivity)
    rw [show L*u*√u*(k*√u) = L*u*k*(√u)^2 by ring,sq_sqrt hu.le,mul_one] at hh
    unfold d
    linarith only [hh]
  have h₀ : exp d ≤ 1+2*d := by
    have hh := add_one_le_exp (-d)
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos d)] at hh
    apply le_of_mul_le_mul_left _ (show 0 < -d+1 by linarith)
    nlinarith
  have h₁ : exp (C*k) ≤ exp k*(1+2*d) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h₀ (exp_pos k).le)
    rw [← exp_add]
    apply exp_le_exp.mpr
    unfold d
    linarith only [mul_le_mul_of_nonneg_right (abs_le.mp he).2 hk.le]
  have h₂ : d*exp k ≤ L*u*(u+√u)*(exp k-1) := by
    have hz : d ≤ L*u^2*(exp k-1) :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp k]) (by positivity)
    linarith only [hz,mul_le_mul_of_nonneg_right hj
      (sub_nonneg.mpr (one_le_exp_iff.mpr hk.le))]
  have hh : exp (C*k)-1 ≤ bonus L u*(exp k-1) := by
    unfold bonus
    linarith only [h₁,h₂]
  have hp := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  have hp' := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hc hk))
  unfold weight Spectrum.p
  field_simp
  rw [mul_comm k C,one_le_div hp']
  linarith only [hh]

theorem unitarity (e : Exterior) (hk : 0 < k) :
    0 < exteriorSpectrum e k ∧ k^2*exteriorSpectrum e k ≤ 4*π^2/e.τ^2 := by
  have hτ := e.temperature.1
  have he := (exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e) k hk
  unfold unscale horizonScale at he
  refine ⟨pos_of_mul_pos_right he.1 (by positivity),?_⟩
  have hh := he.2
  field_simp at hh ⊢
  linarith

def liftFactor (b C L u : ℝ) := b^4/C^4*bonus L u

def change (D : ℝ → ℝ) (C k : ℝ) := C*(D (C*k)*weight (C*k))

theorem tail_change (hu : 0 < u) (hk : 0 < k) (hl : 1 ≤ k*√u) (ht : u ≤ 2*e.τ) :
    exteriorSpectrum e k ≤ 16*π^2*u^2*k^6 := by
  obtain ⟨hp,hq⟩ := unitarity e hk
  have he : 1 ≤ k^8*u^4 := by
    have hh := pow_le_pow_left₀ zero_le_one hl 8
    rwa [one_pow,mul_pow,show (8:ℕ) = 2*4 from rfl,pow_mul (√u),sq_sqrt hu.le] at hh
  have hτ := e.temperature.1
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hk)
  refine hq.trans ?_
  rw [div_le_iff₀ (by positivity)]
  have ht' := pow_le_pow_left₀ hu.le ht 2
  have hu' := mul_le_mul_of_nonneg_left ht' (show 0 ≤ k^8*u^2 by positivity)
  have he' : 1 ≤ 4*k^8*u^2*e.τ^2 := by linarith only [he,hu']
  linarith only [mul_le_mul_of_nonneg_left he' (sq_nonneg π)]

theorem Match.weight_upper (h : Match e u R b) (hk : 0 < k) (hL : 0 ≤ L)
    (he : |dilation e u R-1| ≤ L*u^2) (hs : L*u*√u ≤ 1/2) (ht : u ≤ 2*e.τ) :
    exteriorSpectrum e k*weight k ≤
      liftFactor b (dilation e u R) L u * change (exteriorSpectrum (reference u)) (dilation e u R) k
        + (16*π^2*u^2)*(k^6*weight k) := by
  have hu := h.positive
  have hc := h.dilation_pos
  have hw := weight_pos hk
  have hp := (unitarity (reference u) (mul_pos hc hk)).1
  have hw' := weight_pos (mul_pos hc hk)
  rcases le_total (k*√u) 1 with hl | hl
  · have hh := weight_change hu hk hc hL he hs hl
    have hj := (h.transmission hk).1
    rw [mul_comm k] at hj
    refine le_trans (mul_le_mul hj hh hw.le (by positivity)) ?_
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_right (by positivity))
    unfold liftFactor change
    field_simp
  · have hb : 0 ≤ liftFactor b (dilation e u R) L u * change
        (exteriorSpectrum (reference u)) (dilation e u R) k := by
      unfold liftFactor bonus change
      positivity
    refine le_trans ?_ (le_add_of_nonneg_left hb)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (tail_change hu hk hl ht) hw.le

end HawkingRadiation.Freedom
