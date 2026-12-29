import HawkingRadiation.ReferenceWaveImpedance

/-! # A Planck-integrable second-order remainder for spherical scattering -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave
open Transfer Throat

def response (m A b : ℝ) (g : ℝ → ℝ) (k : ℝ) :=
  Outer.finitePart m k + Inner.finitePart m A b g k

def linearTerm (μ A k : ℝ) := π*k*μ + Throat.loss k/A

def logTerm (μ A b : ℝ) := 11/3*μ^2 + 2*Finite.bMinus A b

def remainder (D : ℝ → ℝ) (t μ A b k : ℝ) :=
  (D k-1-t*linearTerm μ A k-t^2*log (1/t)*logTerm μ A b*k^2)/t^2

def control (α k : ℝ) :=
  Inner.smallC α k + Inner.largeC α k + 144*Outer.second k + 11/3*4*log 12*k^2

theorem tame_control (α : ℝ) : Tame (control α) :=
  ((Inner.tame α).add ((Tame.const 144).mul Outer.tame)).add
    ((Tame.const _).mul (Tame.var.pow 2))

variable {e : Exterior} {t α δ μ A b k N : ℝ} {D : ℝ → ℝ}

theorem point_control (h : Profile e t α δ μ) (hk : 0 < k) (ht : t ≤ α) (ha : t*12 ≤ 1)
    (w : AtCut e t k (D k) N) (v : WallSolution (t*μ) (t*12) k N) :
    |remainder D t μ (e.A 1) (shift e t δ) k| ≤ control α k := by
  have hp := h.time
  have hm := (mul_pos hp h.mass_pos).le
  have hn : N ∈ Ioc (0:ℝ) 2 := by
    rw [← v.density]
    exact ⟨v.outgoing.N_pos hm hk h.outside,
      Schwarzschild.density_le_two v.reflecting v.outgoing hm h.outside h.gap hk⟩
  have hu := Inner.pointwise w h hk ht hn v ha
  have hg : Outer.Cut v.w (t*12) := ⟨hk,hm,h.outside,h.gap,v.reflecting⟩
  have hv := hg.quadratic v.outgoing ha
  have he : log (1/(t*12)) = log (1/t) - log 12 := by
    rw [← div_div,log_div (one_div_pos.mpr hp).ne' (by norm_num)]
  rw [v.density,he] at hv
  have hl := log_nonneg (by norm_num : (1:ℝ) ≤ 12)
  have hc : |11/3*k^2*(t*μ)^2*log 12| ≤ 11/3*4*log 12*k^2*t^2 := by
    rw [abs_of_nonneg (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.mass.1 h.mass.2 2)
      (show 0 ≤ k^2*t^2*log 12 by positivity)]
  unfold Inner.drift at hu
  rw [remainder,abs_div,abs_of_pos (sq_pos_of_pos hp),div_le_iff₀ (sq_pos_of_pos hp),
    control,logTerm,linearTerm,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem normalized (h : Profile e t α δ μ) (hD : FinitePower D) :
    FinitePower (remainder D t μ (e.A 1) (shift e t δ)) ∧
    luminosity (remainder D t μ (e.A 1) (shift e t δ)) =
      (luminosity D - 1 - Spectrum.powerSlope μ (e.A 1)*e.τ -
        Finite.kappa μ (e.A 1) (shift e t δ) 0*e.τ^2*log (1/t))/t^2 := by
  let c := t^2*log (1/t)*logTerm μ (e.A 1) (shift e t δ)
  let F (k : ℝ) := D k*weight k - weight k - (π*(t*μ))*(k*weight k) -
    t*(Throat.loss k/e.A 1*weight k) - c*(k^2*weight k)
  have hi : IntegrableOn (fun k => k*weight k) (Ioi 0) := by simpa using weight_moment 1
  have hl : IntegrableOn (fun k => Throat.loss k/e.A 1*weight k) (Ioi 0) := by
    simp_rw [div_mul_eq_mul_div]
    exact loss_weight_integrable.div_const _
  have hf : IntegrableOn F (Ioi 0) :=
    ((((Integrable.sub hD weight_integrable).sub (hi.const_mul _))).sub (hl.const_mul _)).sub
      ((weight_moment 2).const_mul _)
  have he : (fun k => remainder D t μ (e.A 1) (shift e t δ) k*weight k) = fun k => F k/t^2 := by
    funext k
    unfold F c remainder linearTerm
    ring
  refine ⟨by rw [FinitePower,he]; exact hf.div_const _,?_⟩
  rw [luminosity_integral,he,integral_div]
  unfold F
  erw [integral_sub (((Integrable.sub hD weight_integrable).sub
      (hi.const_mul _)).sub (hl.const_mul _)) ((weight_moment 2).const_mul _),
    integral_sub ((Integrable.sub hD weight_integrable).sub (hi.const_mul _)) (hl.const_mul _),
    integral_sub (Integrable.sub hD weight_integrable) (hi.const_mul _),
    integral_sub hD weight_integrable,integral_const_mul,integral_const_mul,
    integral_const_mul,weighted_loss,weight_unit,weight_first,weight_second,luminosity_integral]
  rw [slope_eq_cost,cost,h.scale,Finite.kappa,Finite.bPlus,planck_mean_square,moment_eq]
  unfold c logTerm
  field_simp
  ring

end HawkingRadiation.ReferenceWave
