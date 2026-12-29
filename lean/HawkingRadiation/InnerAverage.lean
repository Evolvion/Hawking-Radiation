import HawkingRadiation.InnerDenominator

/-! # Exact Planck average of the unperturbed row energy -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Inner

open Density HawkingRadiation.Uniform

variable {e : Exterior} {t u k ρ π₀ m q δ x z s : ℝ} {r p : ℝ → ℝ}

private theorem average {A : Set ℝ} (hA : MeasurableSet A)
    {f : ℝ → ℝ} (hi : IntegrableOn (fun x => r x^3*f x) A)
    {P : ℝ → ℝ} (hc : Continuous P) (he : EqOn P p A) :
    IntegrableOn (fun k => (∫ x in A, phase k (r x) (p x)*f x)*HawkingRadiation.weight k) (Ioi 0) ∧
    (∫ k in Ioi 0, (∫ x in A, phase k (r x) (p x)*f x)*HawkingRadiation.weight k) =
      ∫ x in A, 2*phaseMean (p x)*r x^3*f x := by
  let F (k x : ℝ) := HawkingRadiation.weight k*(r x^3*f x)*(4*sin (k*P x)^2)
  have hF : Integrable (Function.uncurry F) ((volume.restrict (Ioi 0)).prod (volume.restrict A)) := by
    have hh : Continuous (fun z : ℝ × ℝ => 4*sin (z.1*P z.2)^2) := by fun_prop
    refine (weight_integrable.mul_prod hi).mul_bdd hh.aestronglyMeasurable (c := 4) ?_
    filter_upwards with z
    rw [norm_of_nonneg (by positivity)]
    linarith only [sin_sq_le_one (z.1*P z.2)]
  have hid (k : ℝ) : (∫ x in A, F k x) =
      (∫ x in A, phase k (r x) (p x)*f x)*HawkingRadiation.weight k := by
    rw [← integral_mul_const]
    apply setIntegral_congr_fun hA
    intro x hx
    unfold F phase
    rw [he hx]
    ring
  constructor
  · exact hF.integral_prod_left.congr (Eventually.of_forall hid)
  simp_rw [← hid]
  rw [integral_integral_swap hF]
  apply setIntegral_congr_fun hA
  intro x hx
  have hh (k : ℝ) : F k x = 2*HawkingRadiation.phase (p x) k * r x^3*f x := by
    unfold F HawkingRadiation.phase
    rw [he hx]
    ring
  simp_rw [hh,integral_mul_const,integral_const_mul,phaseMean]

theorem K_average (h : Core e t u r) :
    FinitePower (fun k => K u k r (speed e t r)) ∧
    (∫ k in Ioi 0, K u k r (speed e t r)*HawkingRadiation.weight k) =
      power u phaseMean (speed e t r) := by
  have hi : IntegrableOn (fun x => r x^3*speed e t r x) (Ioi u) := by
    apply (h.exact_mass le_rfl).1.bdd_mul
      (((h.cont.pow 3).mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi) (c := 2)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hr := h.region x (le_of_lt hx)
    have hp := zero_lt_one.trans hr.1
    change ‖r x^3‖ ≤ 2
    rw [norm_of_nonneg (by positivity)]
    linarith only [pow_le_pow_left₀ hp.le hr.2 3]
  have hw := average (p := id) measurableSet_Ioi hi continuous_id (fun _ _ => rfl)
  refine ⟨hw.1,hw.2.trans ?_⟩
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  rw [term,cubic,(h.exact_mass (le_of_lt hx)).2,add_sub_cancel]
  rfl

theorem edge_average (hc : ContinuousOn p (Icc (101/100) ρ)) (hρ : 101/100 ≤ ρ) (t : ℝ) :
    FinitePower (fun k => edge ρ t k p) ∧
    (∫ k in Ioi 0, edge ρ t k p*HawkingRadiation.weight k) = radial ρ t p := by
  let P (x : ℝ) := t*p (max (101/100) (min x ρ))
  have hp : Continuous P := continuous_const.mul (hc.comp_continuous
    (continuous_const.max (continuous_id.min continuous_const))
    (fun x => ⟨le_max_left _ _,max_le hρ (min_le_right _ _)⟩))
  have he : EqOn P (fun x => t*p x) (Ioc (101/100) ρ) := by
    intro x hx
    simp [P,min_eq_left hx.2,max_eq_right hx.1.le]
  have hi : IntegrableOn (fun x => x^3*(1:ℝ)) (Ioc (101/100) ρ) :=
    ((continuous_id.pow 3).mul continuous_const).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hw := average (r := id) (f := fun _ => 1) measurableSet_Ioc hi hp he
  simpa only [id_eq,mul_one,FinitePower,edge,radial] using hw

theorem cost_average (h : Core e t u r) (hρ : 60 ≤ ρ) (π₀ : ℝ) :
    FinitePower (fun k => cost e t u ρ π₀ k r) ∧
    (∫ k in Ioi 0, cost e t u ρ π₀ k r*HawkingRadiation.weight k) =
      full ρ t (harmonic ρ π₀ e) e u r := by
  obtain ⟨hi,he⟩ := K_average h
  obtain ⟨hj,hf⟩ := edge_average (harmonic_cont e π₀ hρ) (by linarith) t
  unfold cost whole FinitePower full
  simp_rw [add_mul]
  exact ⟨Integrable.add hi hj,by rw [integral_add hi hj,he,hf]⟩

def net (e : Exterior) (t ρ π₀ : ℝ) (N : ℝ → ℝ) (k : ℝ) :=
  (exteriorSpectrum e k - N k - phaseCost ρ π₀ t k e)*HawkingRadiation.weight k

def discrepancy (e : Exterior) (t ρ π₀ : ℝ) (N : ℝ → ℝ) :=
  sphericalPower e - luminosity N - inner ρ π₀ t e

theorem average_error {N : ℝ → ℝ} (h : Core e t (startTime ρ π₀ t e) (path ρ π₀ t e))
    (hρ : 60 ≤ ρ) (hi : FinitePower N) :
    IntegrableOn (net e t ρ π₀ N) (Ioi 0) ∧
    (∫ k in Ioi 0, net e t ρ π₀ N k) = discrepancy e t ρ π₀ N := by
  obtain ⟨hK,hI⟩ := cost_average h hρ π₀
  have hD := exteriorSpectrum_integrable e
  have hs : IntegrableOn (fun k => exteriorSpectrum e k * HawkingRadiation.weight k -
      N k * HawkingRadiation.weight k) (Ioi 0) := Integrable.sub hD hi
  unfold net
  simp_rw [sub_mul]
  refine ⟨Integrable.sub hs hK,?_⟩
  change (∫ k in Ioi 0, exteriorSpectrum e k * HawkingRadiation.weight k -
    N k * HawkingRadiation.weight k - cost e t (startTime ρ π₀ t e) ρ π₀ k (path ρ π₀ t e) *
      HawkingRadiation.weight k) = _
  rw [integral_sub hs hK,integral_sub hD hi,hI,discrepancy,sphericalPower,luminosity_integral,
    luminosity_integral]
  rfl

end HawkingRadiation.Inner
