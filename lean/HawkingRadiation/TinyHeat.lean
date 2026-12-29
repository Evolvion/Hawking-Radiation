import HawkingRadiation.TinySpectrum
import HawkingRadiation.ImpedanceDiagonal

/-! Uniform heat comparison at a fixed positive observation radius.
Two Poisson weights cover both frequency tails. On the compact band the
relative wall comparison charges its error to the first of those weights. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

open Transfer HawkingRadiation.Uniform.Weyl

namespace Uniform.Weyl

abbrev ReflectingAt (g : ℝ → ℝ) (t a b : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u b = φ k

namespace SpectrumData
variable {g N φ : ℝ → ℝ} {a b t : ℝ}
  (h : SpectrumData g t a N) (hb : a ≤ b) (hφ : ReflectingAt g t a b φ)

include h hb hφ

theorem sample_le {k : ℝ} (hk : 0 < k) : N k*φ k^2 ≤ N k := by
  obtain ⟨w,hw,he⟩ := hφ k hk
  rw [← he]
  exact mul_le_of_le_one_right (h.pos hk).le
    (by linarith [hw.field_le_one h.speed h.start hb,sq_nonneg (w.v b)])

theorem sample_measurable :
    AEStronglyMeasurable (fun k => N k*φ k^2) (volume.restrict (Ioi 0)) := by
  have hi := (h.fatou zero_lt_one hb hφ).1.1
  have hm : Measurable (fun k : ℝ => (k^2+1^2)/k^2) := by fun_prop
  refine (hi.mul hm.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hk' : 0 < k := hk
  simp only [Pi.mul_apply]
  field_simp

theorem sample_finite : FinitePower (fun k => N k*φ k^2) := by
  have hm : Measurable weight := by unfold weight Spectrum.p; fun_prop
  have hi : IntegrableOn (fun k => N k*weight k) (Ioi 0) := h.finite
  refine hi.mono'
    ((h.sample_measurable hb hφ).mul hm.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have he := h.pos hk
  have hw := weight_pos hk
  change ‖N k * φ k^2 * weight k‖ ≤ _
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (h.sample_le hb hφ hk) hw.le

end SpectrumData

private lemma heat_point {k L u η K F D δ : ℝ}
    (hk : 0 < k) (hL : 0 < L) (hu : L ≤ u) (hη : 0 < η) (hK : 0 < K)
    (hF : 0 ≤ F) (hD : 0 ≤ D) (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : δ ≤ L*η^2)
    (hm : k ∈ Icc η K → F ≤ (1+δ)*D) :
    F*k^2*exp (-u*k^2) ≤ D*k^2*exp (-u*k^2) +
      (2*η^2)*(k^2*F/(k^2+η^2)) + (2/L)*(k^2*F/(k^2+K^2)) := by
  have he : exp (-u*k^2) = (exp (u*k^2))⁻¹ := by rw [neg_mul,exp_neg]
  have hl : 1+L*k^2 ≤ exp (u*k^2) := by
    linarith [add_one_le_exp (u*k^2),mul_le_mul_of_nonneg_right hu (sq_nonneg k)]
  have hw : 0 ≤ D*k^2*exp (-u*k^2) := by positivity
  have hn : 0 ≤ (2*η^2)*(k^2*F/(k^2+η^2)) := by positivity
  have hp : 0 ≤ (2/L)*(k^2*F/(k^2+K^2)) := by positivity
  have hr {c d l : ℝ} (hd : 0 < d)
      (hh : c*(k^2+d^2) ≤ l*exp (u*k^2)) :
      c*(F*k^2*exp (-u*k^2)) ≤ l*(k^2*F/(k^2+d^2)) := by
    rw [he,← div_eq_mul_inv,← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀
      (exp_pos _) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hh (mul_nonneg hF (sq_nonneg k))]
  rcases le_total k η with h|h
  · have hh : 1*(k^2+η^2) ≤ 2*η^2*exp (u*k^2) := by
      have hh := Real.one_le_exp (mul_nonneg (hL.trans_le hu).le (sq_nonneg k))
      linarith [pow_le_pow_left₀ hk.le h 2,mul_le_mul_of_nonneg_left hh (sq_nonneg η)]
    simpa only [one_mul] using (hr hη hh).trans
      ((le_add_of_nonneg_left hw).trans (le_add_of_nonneg_right hp))
  rcases le_total K k with h'|h'
  · have hh : 1*(k^2+K^2) ≤ 2/L*exp (u*k^2) := by
      rw [div_mul_eq_mul_div,le_div_iff₀ hL]
      linarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hK.le h' 2) hL.le]
    simpa only [one_mul] using (hr hK hh).trans
      (le_add_of_nonneg_left (add_nonneg hw hn))
  have hh : δ*(k^2+η^2) ≤ 2*η^2*exp (u*k^2) := by
    linarith only [mul_le_mul_of_nonneg_right hδ₂ (sq_nonneg k),
      mul_le_mul_of_nonneg_right hδ₁ (sq_nonneg η),
      mul_le_mul_of_nonneg_left hl (sq_nonneg η),mul_nonneg (sq_nonneg η) (exp_pos (u*k^2)).le]
  have hdiff : F ≤ D + δ*F := by
    rcases le_total D F with hd|hd
    · linarith [hm ⟨h,h'⟩,mul_le_mul_of_nonneg_left hd hδ]
    · exact hd.trans (le_add_of_nonneg_right (mul_nonneg hδ hF))
  linarith only [hr hη hh,hp,mul_le_mul_of_nonneg_right hdiff
    (mul_nonneg (sq_nonneg k) (exp_pos (-u*k^2)).le)]

theorem SpectrumData.heat_bound {g N φ D : ℝ → ℝ} {a b t u L η K δ : ℝ}
    (h : SpectrumData g t a N) (hb : a ≤ b) (hφ : ReflectingAt g t a b φ)
    (hD : FinitePower D) (hp : ∀ k, 0 < k → 0 ≤ D k)
    (hL : 0 < L) (hu : L ≤ u) (hη : 0 < η) (hK : 0 < K)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hδ₂ : δ ≤ L*η^2)
    (hm : ∀ k ∈ Icc η K, N k ≤ (1+δ)*D k) :
    Heat.diagonal (fun k => N k*φ k^2) u ≤ Heat.diagonal D u +
      (2*η+2/(L*K))/b^2 := by
  have hb' := (h.speed.radius_pos h.start).trans_le hb
  have h₀ := hL.trans_le hu
  have hi := Heat.gaussian_integrable (h.sample_finite hb hφ) h₀
  have hj := Heat.gaussian_integrable hD h₀
  have he := h.fatou hη hb hφ
  have hf := h.fatou hK hb hφ
  have ha := he.1.const_mul (2*η^2)
  have hc := hf.1.const_mul (2/L)
  have hh := integral_mono_ae hi ((hj.add ha).add hc)
  have hd : (∫ k in Ioi 0, N k*φ k^2*k^2*exp (-u*k^2)) ≤
      (∫ k in Ioi 0, D k*k^2*exp (-u*k^2)) +
      (2*η^2)*(π/(2*η*b^2)) + (2/L)*(π/(2*K*b^2)) := by
    refine le_trans (hh ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      have hh := heat_point hk hL hu hη hK (mul_nonneg (h.pos hk).le (sq_nonneg (φ k)))
        (hp k hk) hδ hδ₁ hδ₂ (fun hx => (h.sample_le hb hφ hk).trans (hm k hx))
      simpa only [Pi.add_apply, mul_assoc] using hh
    · erw [integral_add (hj.add ha) hc,integral_add hj ha,integral_const_mul,
        integral_const_mul]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left he.2 (by positivity)))
        (mul_le_mul_of_nonneg_left hf.2 (by positivity))
  unfold Heat.diagonal
  refine (mul_le_mul_of_nonneg_left hd (by positivity)).trans_eq ?_
  generalize (∫ k in Ioi 0, D k*k^2*exp (-u*k^2)) = y
  field_simp
  ring

end Uniform.Weyl

open HawkingRadiation.Uniform

theorem TinyWall.heat_bound {e : ℕ → Exterior} {J : ℕ → ℕ} {b L ε : ℝ}
    (h : TinyWall e (horizonScale ∘ e) J) (hb : 0 < b) (hL : 0 < L) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ {N φ : ℝ → ℝ},
      SpectrumData (thermal (e n) (horizonScale (e n))) (horizonScale (e n)) (dyad (J n)) N →
      ReflectingAt (thermal (e n) (horizonScale (e n))) (horizonScale (e n)) (dyad (J n)) b φ →
      ∀ u, L ≤ u → Heat.diagonal (fun k => N k * φ k ^ 2) u ≤
        Heat.diagonal (exteriorSpectrum (e n)) u + ε := by
  let η := ε*b^2/4
  let K := 1/(L*η)
  let δ := min 1 (L*η^2)
  have hη : 0 < η := by unfold η; positivity
  have hK : 0 < K := by unfold K; positivity
  have hδ : 0 < δ := by unfold δ; positivity
  have he : (2*η+2/(L*K))/b^2 = ε := by
    unfold K η
    field_simp
    ring
  filter_upwards [h.radius.eventually_lt_const hb, h.physical_relative hη hK hδ]
    with n hn hm N φ hN hφ u hu
  have hd (k : ℝ) (hk : 0 < k) : 0 ≤ exteriorSpectrum (e n) k := by
    have hh := ((exteriorSpectrum_physical (e n)).transmission_bounds
      (horizonScale_pos (e n)) k hk).1
    exact (pos_of_mul_pos_right hh (by positivity)).le
  rw [← he]
  exact hN.heat_bound hn.le hφ (exteriorSpectrum_integrable (e n)) hd hL hu hη hK
    hδ.le (min_le_left _ _) (min_le_right _ _) (hm hN)

end HawkingRadiation
