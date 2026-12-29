import HawkingRadiation.WarmBudget

/-! # A certificate-free bound from τ = 0.17 to τ = 1

Three choices of the Boltzmann tangent suffice up to τ = 0.65.
All endpoints are checked by rational inequalities. -/
noncomputable section
namespace HawkingRadiation.Uniform
open MeasureTheory Set Real Filter

private def slack (c y τ : ℝ) :=
  60*((y*(y^2/2+1.63)+y+1)*τ - y*π^2*(2+τ)/3) - c*π^2*exp y*τ^3

private lemma chord {a b c y t : ℝ} (hc : 0 ≤ c) (ha : 0 ≤ a) (hab : a < b)
    (ht : t ∈ Icc a b) (h₁ : 0 < slack c y a) (h₂ : 0 < slack c y b) :
    0 < slack c y t := by
  have he : (b-a)*slack c y t =
      (b-t)*slack c y a + (t-a)*slack c y b +
      c*π^2*exp y*(b-a)*(t-a)*(b-t)*(a+b+t) := by
    unfold slack
    ring
  have hta := sub_nonneg.mpr ht.1
  have hbt := sub_nonneg.mpr ht.2
  have hh := sub_pos.mpr hab
  have hpos : 0 < (b-t)*slack c y a + (t-a)*slack c y b := by
    rcases ht.1.eq_or_lt with rfl | h
    · simpa using mul_pos hh h₁
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hbt h₁.le)
        (mul_pos (sub_pos.mpr h) h₂)
  have hp := ha.trans ht.1
  have hb := ha.trans hab.le
  apply pos_of_mul_pos_right _ hh.le
  rw [he]
  exact add_pos_of_pos_of_nonneg hpos (by positivity)

private lemma endpoint {c τ : ℝ} (y : ℕ) (hc : 0 ≤ c) (ht : 0 ≤ τ)
    (hu : 3.141592654^2*(20*y*(2+τ)+c*2.718281829^y*τ^3) <
      60*(y*((y:ℝ)^2/2+1.63)+y+1)*τ) : 0 < slack c y τ := by
  have hp : π^2 ≤ 3.141592654^2 :=
    pow_le_pow_left₀ pi_pos.le (pi_lt_d20.le.trans (by norm_num)) _
  have he : exp y ≤ 2.718281829^y := by
    rw [← exp_one_pow]
    exact pow_le_pow_left₀ (exp_pos _).le (exp_one_lt_d9.le.trans (by norm_num)) _
  have hx : 20*y*(2+τ)+c*exp y*τ^3 ≤ 20*y*(2+τ)+c*2.718281829^y*τ^3 := by gcongr
  have hs := (mul_le_mul hp hx (by positivity) (by positivity)).trans_lt hu
  unfold slack
  linarith

private lemma warm_tangent {τ : ℝ} (ht : τ ∈ Icc (0.17:ℝ) 0.65) :
    ∃ c y : ℝ, 1+τ/8 ≤ c ∧ 5 ≤ y ∧ 0 < slack c y τ := by
  rcases le_total τ 0.2 with h|h
  · refine ⟨1.025,10,by linarith,by norm_num,chord (by norm_num)
      (by norm_num) (by norm_num) ⟨ht.1,h⟩ ?_ ?_⟩ <;>
      exact endpoint 10 (by norm_num) (by norm_num) (by norm_num)
  rcases le_total τ 0.32 with h'|h'
  · refine ⟨1.18,9,by linarith,by norm_num,chord (by norm_num)
      (by norm_num) (by norm_num) ⟨h,h'⟩ ?_ ?_⟩ <;>
      exact endpoint 9 (by norm_num) (by norm_num) (by norm_num)
  · refine ⟨1.27,7,by linarith [ht.2],by norm_num,chord (by norm_num)
      (by norm_num) (by norm_num) ⟨h',ht.2⟩ ?_ ?_⟩ <;>
      exact endpoint 7 (by norm_num) (by norm_num) (by norm_num)

private lemma score {c τ y : ℝ} (ht : 0 < τ) (hs : 0 < slack c y τ) :
    c < 60/(π^2*τ^2)*(exp (-y)*(y*(y^2/2 + 1.63 - π^2/(3*τ/(2+τ))) + y + 1)) := by
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ π^2*exp y*τ^3)
  have he : π^2*exp y*τ^3*(60/(π^2*τ^2)*
      (exp (-y)*(y*(y^2/2 + 1.63 - π^2/(3*τ/(2+τ))) + y + 1))) =
      60*((y*(y^2/2+1.63)+y+1)*τ - y*π^2*(2+τ)/3) := by
    rw [exp_neg]
    field_simp
    ring
  rw [he]
  unfold slack at hs
  linarith

theorem warm_exterior (e : Exterior) (hτ : 0.17 ≤ e.τ) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  rcases le_total 0.65 e.τ with hh|hh
  · exact (hot_exterior e hh).2
  obtain ⟨c,y,hc,hy,hs⟩ := warm_tangent ⟨hτ,hh⟩
  let G := unscale (horizonScale e) (exteriorSpectrum e)
  have hp := (exteriorSpectrum_physical e).transmission_bounds (horizonScale_pos e)
  have hm : Measurable G := by
    have := exteriorSpectrum_measurable e
    unfold G unscale
    fun_prop
  have ht := e.temperature.1
  have he : luminosity (scalar e.τ G) = luminosity (exteriorSpectrum e) := by
    unfold luminosity Spectrum.total
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro k hk
    have hk' : 0 < k := hk
    dsimp only [scalar,G,unscale,horizonScale]
    rw [mul_pow,mul_assoc (4:ℝ) ((e.τ/(4*π))^2),mul_div_cancel_left₀ _ (by positivity)]
  have hb : (∫ k in Ioi 0, -log (G k)) ≤ π^2/(3*e.τ/(2+e.τ)) := by
    rw [div_div_eq_mul_div]
    exact warm_log_budget e
  rw [← he,luminosity_scalar ht]
  exact hc.trans_lt ((score ht hs).trans_le (mul_le_mul_of_nonneg_left
    (integral_lower hm hp (exterior_log_budget e).1 hb hy) (by positivity)))

end HawkingRadiation.Uniform
