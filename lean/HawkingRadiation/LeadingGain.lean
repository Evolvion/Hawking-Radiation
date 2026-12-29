import HawkingRadiation.LeadingFloor

/-!
# Strict heat gain on an interval implies a strict Planck gain

The constants are independent of the two spectra, which can individually
be signed. Positive-time truncation allows the comparison without any
integrability assumption at zero heat time.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat Heat.Slab

variable {l r ε d : ℝ} {N : ℝ → ℝ}

theorem finite_abs (hi : FinitePower N) : FinitePower (fun k => |N k|) := by
  refine hi.integrable.abs.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [abs_mul,abs_of_pos (weight_pos hk)]

private theorem cut_integral (hi : FinitePower N) (hn : ∀ u, 0 < u → 0 ≤ diagonal N u)
    (hε : 0 < ε) (hr : l < r)
    (hs : ∀ u ∈ Ioc l r, ε ≤ diagonal N u) (hd : 0 < d) (hd' : d ≤ l) :
    (r-l)*(exp (-(1/c₀*r))*ε) ≤ ∫ u in Ioi 0, cut (1/c₀) d u * diagonal N u := by
  have hc := c₀_pos
  let F := fun u => exp (-(1/c₀*u)) * diagonal N u
  have hF : IntegrableOn F (Ioi d) := by
    have hg : ContinuousOn F (Ioi d) :=
      (show Continuous (fun u => exp (-(1/c₀*u))) by fun_prop).continuousOn.mul
        ((diagonal_continuous hi).mono (Ioi_subset_Ioi hd.le))
    let P := fun k => |N k|
    have hp := finite_abs hi
    have ht := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr
      (by positivity : 0 < 1/c₀)) d).integrable.mul_const (diagonal P d)
    apply ht.mono' (hg.aestronglyMeasurable measurableSet_Ioi)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have h₀ := hd.trans hu
    unfold F
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (hn _ h₀)),neg_mul]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    apply le_trans _ (diagonal_anti (fun k _ => abs_nonneg (N k)) hp hd (le_of_lt hu))
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2/π)
    apply setIntegral_mono_on (gaussian_integrable hi h₀) (gaussian_integrable hp h₀)
      measurableSet_Ioi
    intro k _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)) (exp_pos _).le
  have hsub : Ioc l r ⊆ Ioi d := fun _ hu => hd'.trans_lt hu.1
  have h₀ : 0 ≤ᵐ[volume.restrict (Ioi d)] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    exact mul_nonneg (exp_pos _).le (hn _ (hd.trans hu))
  have h₁ := setIntegral_mono_set hF h₀ (s := Ioc l r)
    (Eventually.of_forall fun _ h => hsub h)
  simp only [cut,← indicator_mul_left,setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.mpr (Ioi_subset_Ioi hd.le)]
  refine le_trans ?_ h₁
  rw [show (r-l)*(exp (-(1/c₀*r))*ε) =
      ∫ _ in Ioc l r, exp (-(1/c₀*r))*ε by
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hr.le),smul_eq_mul]]
  apply setIntegral_mono_on (integrableOn_const (by simp)) (hF.mono_set hsub) measurableSet_Ioc
  intro u hu
  exact mul_le_mul (exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left hu.2 (by positivity)))) (hs u hu) hε.le (exp_pos _).le

theorem interval_gain (hε : 0 < ε) (hl : 0 < l) (hr : l < r) :
    ∃ C > 0, ∀ {N : ℝ → ℝ}, FinitePower N → (∀ u, 0 < u → 0 ≤ diagonal N u) →
      (∀ u ∈ Ioc l r, ε ≤ diagonal N u) → C ≤ luminosity N := by
  let L := (2/π)*c₀
  let z := (r-l)*(exp (-(1/c₀*r))*ε)/L
  have hc := c₀_pos
  have hL : 0 < L := by unfold L; positivity
  have hz : 0 < z := div_pos (mul_pos (sub_pos.mpr hr) (mul_pos (exp_pos _) hε)) hL
  obtain ⟨q,hq,hq'⟩ := strict_multiplier hl
  refine ⟨q*z/(π^4/15),by positivity,?_⟩
  intro N hi hn hs
  let f := fun k => N k*k^2
  let g := fun k => f k * (1/(1+c₀*k^2))
  have hf : Positive f := fun u hu => ⟨gaussian_integrable hi hu,
    nonneg_of_mul_nonneg_right (hn _ hu) (by positivity : 0 < 2/π)⟩
  have hg : Positive g := (Multiplier.resolvent hc.le).preserve hf
  have he (k : ℝ) : g k * remainder k = (π^4/15)*(N k*weight k) := by
    have hh : 1+c₀*k^2 ≠ 0 := by positivity
    unfold g
    rw [remainder,mul_assoc,← mul_assoc (1/_),one_div,inv_mul_cancel₀ hh,one_mul]
    unfold f weight Spectrum.p planck
    field_simp
  have hgi : IntegrableOn (fun k => g k * remainder k) (Ioi 0) := by
    simp_rw [he]
    exact hi.integrable.const_mul _
  have hx := hq' hz.le hg hgi (by
    intro d hd hd'
    have hm := cut_integral hi hn hε hr hs hd hd'
    have hu := cut_identity hf hc hd
    unfold f at hu
    unfold Heat.diagonal at hm
    rw [hu] at hm
    unfold z
    rw [div_le_iff₀ hL]
    refine hm.trans ?_
    have h₀ := mul_nonneg hL.le (hg d hd).2
    have h₁ := exp_le_one_iff.mpr (neg_nonpos.mpr (show 0 ≤ 1/c₀*d by positivity))
    refine le_trans ?_ ((mul_le_of_le_one_left h₀ h₁).trans (mul_comm _ _).le)
    unfold L g f
    exact le_of_eq (by ring))
  simp_rw [he] at hx
  rw [integral_const_mul] at hx
  rw [div_le_iff₀ (by positivity),mul_comm _ (π^4/15),luminosity_integral]
  exact hx

theorem strict_heat_comparison (hε : 0 < ε) (hl : 0 < l) (hr : l < r) :
    ∃ C > 0, ∀ {D N : ℝ → ℝ}, FinitePower D → FinitePower N →
      (∀ u, 0 < u → diagonal N u ≤ diagonal D u) →
      (∀ u ∈ Ioc l r, diagonal N u + ε ≤ diagonal D u) →
      luminosity N + C ≤ luminosity D := by
  obtain ⟨C,hC,h⟩ := interval_gain hε hl hr
  refine ⟨C,hC,?_⟩
  intro D N hi hj ho hs
  let F := fun k => D k - N k
  have hf : FinitePower F := by
    unfold FinitePower F
    simp_rw [sub_mul]
    exact hi.integrable.sub hj.integrable
  have he (u : ℝ) (hu : 0 < u) : diagonal F u = diagonal D u - diagonal N u := by
    simp only [Heat.diagonal,F,sub_mul]
    rw [integral_sub (gaussian_integrable hi hu) (gaussian_integrable hj hu),mul_sub]
  have ht := h hf (fun u hu => by rw [he _ hu]; exact sub_nonneg.mpr (ho u hu))
    (fun u hu => by rw [he _ (hl.trans hu.1),le_sub_iff_add_le']; exact hs _ hu)
  simp only [luminosity_integral,F,sub_mul] at ht
  rw [integral_sub hi hj,le_sub_iff_add_le'] at ht
  rwa [luminosity_integral,luminosity_integral]

end HawkingRadiation.Leading
