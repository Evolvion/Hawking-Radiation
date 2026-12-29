import HawkingRadiation.WallWeightKernel

/-! # The quadratic discount and the logarithmic derivative -/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Heat Transfer Weyl

variable {x α : ℝ}

def eta (α : ℝ) := √(50/α-625)
def factor (α x : ℝ) := 1+α*x*(1+x/50)
def potential (α x : ℝ) := √x/2 + log (1+x/(4*π^2)) + log (factor α x)

theorem half_integral (hx : 0 < x) :
    (∫ t in Ioi 0, exp (-(x*t))*(1/(4*√(π*t)))) = 1/(4*√x) := by
  have hh := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1/2) (by norm_num) hx
  have he : (∫ t in Ioi 0, exp (-(x*t))*(1/(4*√(π*t)))) =
      (1/(4*√π))*(∫ t in Ioi 0, t ^ ((1:ℝ)/2-1)*exp (-(x*t))) := by
    rw [← integral_const_mul]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    dsimp only
    rw [show (1:ℝ)/2-1=-(1/2) by ring,rpow_neg (le_of_lt ht),
      ← sqrt_eq_rpow,sqrt_mul pi_pos.le]
    ring
  rw [he,hh,Gamma_one_half_eq,← sqrt_eq_rpow,one_div x,sqrt_inv]
  field_simp

theorem transform_kernel (η : ℝ) (hx : 0 < x) :
    IntegrableOn (fun s => exp (-(x*s))*logKernel η s) (Ioi 0) ∧
    laplace (logKernel η) x =
      1/(4*√x)+1/(x+4*π^2)+2*((x+25)/((x+25)^2+η^2)) := by
  have h₁ : IntegrableOn (fun t => exp (-(x*t))*(1/(4*√(π*t)))) (Ioi 0) := by
    by_contra hn
    have hh := half_integral hx
    rw [integral_undef hn] at hh
    exact (by positivity : 0 < 1/(4*√x)).ne hh
  have h₂ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < x+4*π^2)) 0
  have hv := (Finite.laplace_cis η _ (by positivity : 0 < x+25)).2
  have h₃ : IntegrableOn (fun t => exp (-(x+25)*t)*cos (η*t)) (Ioi 0) := by
    by_contra hn
    rw [integral_undef hn] at hv
    exact (by positivity : 0 < (x+25)/((x+25)^2+η^2)).ne hv
  have he (t : ℝ) : exp (-(x*t))*logKernel η t =
      exp (-(x*t))*(1/(4*√(π*t))) + exp (-(x+4*π^2)*t) +
      2*(exp (-(x+25)*t)*cos (η*t)) := by
    unfold logKernel
    simp only [neg_mul,add_mul,neg_add,exp_add]
    ring
  unfold laplace
  simp_rw [he]
  refine ⟨(h₁.add h₂).add (h₃.const_mul 2),?_⟩
  erw [integral_add (h₁.add h₂) (h₃.const_mul 2), integral_add h₁ h₂,integral_const_mul,
    half_integral hx,hv,integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity : 0 < x+4*π^2))]
  rw [mul_zero,exp_zero,neg_div_neg_eq]

theorem factor_pos (ha : 0 ≤ α) (hx : 0 ≤ x) : 0 < factor α x := by unfold factor; positivity

theorem derivative (ha : 0 < α) (hu : α ≤ 0.005) (hx : 0 < x) :
    HasDerivAt (potential α) (laplace (logKernel (eta α)) x) x := by
  have he : α*((x+25)^2+eta α^2) = 50*factor α x := by
    have hh : 0 ≤ 50/α-625 := by field_simp; linarith
    rw [eta,sq_sqrt hh,factor]
    field_simp
    ring
  have hz : (x+25)^2+eta α^2 = 50*factor α x/α := (eq_div_iff ha.ne').mpr
    ((mul_comm ..).trans he)
  have hd := hasDerivAt_id' x
  have hf := ((hd.const_mul α).fun_mul ((hd.div_const 50).const_add 1)).const_add 1
  have hs := ((hd.div_const (4*π^2)).const_add 1).log (by positivity)
  have hp := factor_pos ha.le hx.le
  apply ((((Real.hasDerivAt_sqrt hx.ne').div_const 2).fun_add hs).fun_add
    (hf.log hp.ne')).congr_deriv
  rw [(transform_kernel _ hx).2,hz]
  unfold factor
  field_simp
  ring

theorem bounded_multiplier (ha : 0 < α) (hu : α ≤ 0.005) :
    Multiplier (fun k => exp (-potential α (k^2))) := by
  apply Multiplier.of_log_derivative (K := logKernel (eta α))
    (fun _ hx => (transform_kernel _ hx).1) (logKernel_nonneg _) (fun _ hx => derivative ha hu hx)
  have hh : ContinuousAt (potential α) 0 := by
    unfold potential factor
    fun_prop (disch := norm_num)
  simpa [potential,factor] using (hh.tendsto.mono_left
    (nhdsWithin_le_nhds (s := Ioi (0:ℝ))))

end HawkingRadiation.Uniform.ColdWall
