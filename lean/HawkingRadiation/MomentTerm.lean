import HawkingRadiation.InnerSample

/-! # Retaining the first moment in a comparison of the two optical densities -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Moment
open Density HawkingRadiation.Inner

def price := Transfer.bandWeight/9

theorem positive : 0 < price := div_pos Transfer.bandWeight_pos (by norm_num)

variable {s u t χ : ℝ} {h g : ℝ → ℝ}

theorem ramp_price (ht : 0 < t) (ht' : t ≤ 1) (hs : t ≤ s) :
    price*t*ramp s ≤ 2*phaseMean s := by
  have hh : t ≤ ramp s := le_min ht' hs
  have hp := ramp_nonneg (ht.le.trans hs)
  have he := phase_lower (ht.le.trans hs)
  rw [← ramp_sq (ht.le.trans hs)] at he
  unfold price
  linarith only [he,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh hp)
    Transfer.bandWeight_pos.le]

theorem term_bound (p : Profile u 1 h) (q : Profile u 1 g) (ht : 0 < t)
    (hu : t ≤ u) (hu' : u ≤ 1) (hχ : χ ∈ Icc (0:ℝ) 2) (hs : u < s) :
    price*t*(ramp s*h s) + χ*term phaseMean g s ≤
      term phaseMean h s + 2*price*t*(ramp s*g s) +
        2*kernelBound*(Density.weight s*error χ h g s) +
        48*kernelBound*(Density.weight s*tail g s*g s) := by
  have hp := p.range hs.le
  have hq := q.range hs.le
  have hh := p.nonneg s hs
  have hg := q.nonneg s hs
  have hz := ramp_nonneg ((ht.le.trans hu).trans hs.le)
  have hl := ramp_price ht (hu.trans hu') (hu.trans hs.le)
  have hφ := (phase_kernel.bound s).1
  have hK : phaseMean s ≤ kernelBound*Density.weight s := (phase_kernel.bound s).2
  have hw := weight_nonneg s
  have hb := kernelBound_pos
  have hm := positive
  have hf : 1 ≤ cubic (tail h s) :=
    one_le_pow₀ (le_add_of_nonneg_right hp.1)
  have hx : cubic (tail g s)-1 ≤ 12*tail g s := by
    have hc := cubic_weighted (x:=0) (left_mem_Icc.mpr zero_le_one) hq
      hq.1 (by simp : 1*(tail g s-0) ≤ tail g s)
    norm_num [cubic,lip] at hc ⊢
    exact hc
  have he := error_nonneg χ h g s
  have h₀ : (2*phaseMean s-price*t*ramp s)*(χ*g s-h s) ≤
      2*kernelBound*Density.weight s * error χ h g s := by
    refine (mul_le_mul_of_nonneg_left (le_max_left _ 0) (sub_nonneg.mpr hl)).trans ?_
    apply mul_le_mul_of_nonneg_right _ he
    linarith only [hK,show 0 ≤ price*t*ramp s by positivity]
  have h₁ := mul_le_mul_of_nonneg_left hf (show 0 ≤ 2*phaseMean s*h s by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ 2*χ*phaseMean s*g s by have := hχ.1; positivity)
  have h₃ := mul_le_mul_of_nonneg_right
    (mul_le_mul hχ.2 hK hφ (by norm_num : (0:ℝ) ≤ 2)) (mul_nonneg hq.1 hg)
  have h₄ := mul_le_mul_of_nonneg_right hχ.2 (show 0 ≤ price*t*ramp s*g s by positivity)
  unfold term
  linarith only [h₀,h₁,h₂,h₃,h₄]

theorem compare (p : Profile u 1 h) (q : Profile u 1 g) (ht : 0 < t)
    (hu : t ≤ u) (hu' : u ≤ 1) (hχ : χ ∈ Icc (0:ℝ) 2)
    (ih : IntegrableOn (fun s => ramp s*h s) (Ioi u))
    (ig : IntegrableOn (fun s => ramp s*g s) (Ioi u)) :
    price*t*first u h + χ*power u phaseMean g ≤
      power u phaseMean h + 2*price*t*first u g +
        2*kernelBound*deficit u χ h g + 48*kernelBound*moment u g := by
  have hh := p.term_integrable phase_kernel
  have hg := q.term_integrable phase_kernel
  have hd := deficit_integrable p q χ
  have hm := q.moment_integrable
  have L := (ih.const_mul (price*t)).add (hg.const_mul χ)
  have R := ((hh.add (ig.const_mul (2*price*t))).add (hd.const_mul (2*kernelBound))).add
    (hm.const_mul (48*kernelBound))
  have he := setIntegral_mono_on L R measurableSet_Ioi
    (fun s hs => term_bound p q ht hu hu' hχ hs)
  rw [integral_add' (ih.const_mul _) (hg.const_mul _),
    integral_add' ((hh.add (ig.const_mul _)).add (hd.const_mul _)) (hm.const_mul _),
    integral_add' (hh.add (ig.const_mul _)) (hd.const_mul _),
    integral_add' hh (ig.const_mul _)] at he
  simp only [integral_const_mul] at he
  exact he

end HawkingRadiation.Moment
