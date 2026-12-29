import HawkingRadiation.GaussianPair
import HawkingRadiation.HotAnalytic

/-! Spectral and Riccati data obtained from the finite transfer equations. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Set Real
open scoped ComplexConjugate

/-- A common bounded optical density on a finite segment. The amplitudes
satisfy the radial transfer equations for every complex frequency. -/
structure Segment (a b : ℝ) where
  v : ℝ → ℝ
  wave : ∀ k : ℂ, LeadFlow a b k
  optical : ∀ k, (wave k).v = v
  finite : ∃ V : ℝ, 0 ≤ V ∧ ∀ R ∈ Ioo a b, v R ≤ V

namespace Segment
variable {a b : ℝ} (p : Segment a b)

def A (k : ℂ) := (p.wave k).a b
def α (x R : ℝ) := ((p.wave (Complex.I*√x)).a R).re
def γ (x R : ℝ) := ((p.wave (Complex.I*√x)).b R).re

include p in
lemma left : 0 < a := (p.wave 0).left
include p in
lemma order : a ≤ b := (p.wave 0).order

lemma hv (R : ℝ) (hr : R ∈ Ioo a b) : 0 ≤ p.v R := by
  rw [← p.optical 0]
  exact (p.wave 0).hv R hr

theorem reflection {k : ℂ} (hk : 0 ≤ k.im) : p.A (-conj k) = conj (p.A k) :=
  (p.wave k).reflection hk (p.wave _) (by rw [p.optical, p.optical])

theorem entire : Differentiable ℂ p.A := by
  obtain ⟨V,hV,hv⟩ := p.finite
  exact terminal_differentiable p.wave hV
    (fun R hr => ⟨p.hv R hr,hv R hr⟩) p.optical

theorem bounded : BoundedAmplitude p.A where
  analytic k _ := p.entire.analyticAt k
  lower k hk := (p.wave k).lower hk _ (right_mem_Icc.mpr p.order)
  upper := ⟨b/a, fun k hk => (p.wave k).upper hk _ (right_mem_Icc.mpr p.order)⟩
  even k := by
    have he := p.reflection (k := (k:ℂ)) (by simp)
    rw [Complex.conj_ofReal] at he
    rw [Complex.ofReal_neg,he,Complex.norm_conj]

lemma α₀ (x : ℝ) : p.α x a = 1 := by rw [α, LeadFlow.a₀,Complex.one_re]
lemma γ₀ (x : ℝ) : p.γ x a = 0 := by rw [γ, LeadFlow.b₀,Complex.zero_re]

lemma α_cont (x : ℝ) : ContinuousOn (p.α x) (Icc a b) :=
  Complex.continuous_re.comp_continuousOn (p.wave _).ca

lemma γ_cont (x : ℝ) : ContinuousOn (p.γ x) (Icc a b) :=
  Complex.continuous_re.comp_continuousOn (p.wave _).cb

lemma α_deriv (x : ℝ) {R : ℝ} (hr : R ∈ Ioo a b) :
    HasDerivAt (p.α x) (p.γ x R/R) R := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt R
    ((p.wave (Complex.I*√x)).da R hr)
  exact hd.congr_deriv (Complex.div_ofReal_re _ _)

lemma γ_deriv (x : ℝ) {R : ℝ} (hr : R ∈ Ioo a b) :
    HasDerivAt (p.γ x) (p.α x R/R - 2*√x*p.v R*p.γ x R) R := by
  let q := p.wave (Complex.I*√x)
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt R (q.db R hr)
  refine hd.congr_deriv ?_
  change (q.a R / R + 2*Complex.I*(Complex.I*√x)*q.v R*q.b R).re =
    (q.a R).re/R-2*√x*p.v R*(q.b R).re
  have hv : q.v = p.v := p.optical _
  rw [hv,Complex.add_re,Complex.div_ofReal_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

lemma flux (x : ℝ) {R : ℝ} (hr : R ∈ Icc a b) :
    1 ≤ p.α x R^2-p.γ x R^2 := by
  have hd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt
      (fun r => p.α x r^2-p.γ x r^2) (4*√x*p.v t*p.γ x t^2) t := by
    refine (((p.α_deriv x ht).fun_pow 2).sub ((p.γ_deriv x ht).fun_pow 2)).congr_deriv ?_
    norm_num
    ring
  have hm : MonotoneOn (fun r => p.α x r^2-p.γ x r^2) (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (((p.α_cont x).pow 2).sub ((p.γ_cont x).pow 2))
      (f' := fun t => 4*√x*p.v t*p.γ x t^2) ?_ ?_
    · rw [interior_Icc]
      exact fun t ht => (hd t ht).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      have := p.hv t ht
      positivity
  simpa [p.α₀,p.γ₀] using hm (left_mem_Icc.mpr p.order) hr hr.1

lemma α_ne (x : ℝ) {R : ℝ} (hr : R ∈ Icc a b) : p.α x R ≠ 0 :=
  sq_pos_iff.mp (by nlinarith [p.flux x hr,sq_nonneg (p.γ x R)])

def ratio (x R : ℝ) := p.γ x R/p.α x R

lemma ratio_cont (x : ℝ) : ContinuousOn (p.ratio x) (Icc a b) :=
  (p.γ_cont x).div (p.α_cont x) (fun _ hr => p.α_ne x hr)

lemma ratio_deriv (x : ℝ) {R : ℝ} (hr : R ∈ Ioo a b) :
    HasDerivAt (p.ratio x) (1/R*(1-p.ratio x R^2)-2*√x*p.v R*p.ratio x R) R := by
  have hn := p.α_ne x (Ioo_subset_Icc_self hr)
  refine ((p.γ_deriv x hr).fun_div (p.α_deriv x hr) hn).congr_deriv ?_
  have hR := p.left.trans hr.1
  unfold ratio
  field_simp
  ring

lemma ratio_range (x : ℝ) {R : ℝ} (hr : R ∈ Icc a b) : p.ratio x R ∈ Ico 0 1 := by
  have hb (t : ℝ) (ht : t ∈ Icc a b) : |p.ratio x t| < 1 := by
    rw [ratio,abs_div,div_lt_one (abs_pos.mpr (p.α_ne x ht))]
    exact sq_lt_sq.mp (by linarith [p.flux x ht])
  refine ⟨barrier (p.ratio_cont x) (by simp [ratio,p.γ₀])
    (g := fun r => 1/r*(1-p.ratio x r^2)-2*√x*p.v r*p.ratio x r)
    (fun _ h => p.ratio_deriv x h) ?_ hr, (le_abs_self _).trans_lt (hb R hr)⟩
  intro r h hn
  have hpp := p.left.trans h.1
  have hv := p.hv r h
  have hq := (sq_lt_sq.mpr (by simpa using hb r (Ioo_subset_Icc_self h) :
    |p.ratio x r| < |(1:ℝ)|))
  exact sub_nonneg.mpr (le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn.le)
    (mul_nonneg (by positivity) (by linarith)))

def forward : Forward a b p.A where
  β R := 1/R
  v := p.v
  l := p.ratio
  rates R hr := ⟨one_div_nonneg.mpr (p.left.trans hr.1).le,p.hv R hr⟩
  start x _ := by simp [ratio,p.γ₀]
  cont x _ := p.ratio_cont x
  range x _ _ hr := p.ratio_range x hr
  flow x _ _ hr := p.ratio_deriv x hr
  L x R := log (p.α x R)
  initial x _ := by simp [p.α₀]
  final x _ := by
    have he := p.reflection (k := Complex.I*√x) (by simp)
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg] at he
    have hn : ‖p.A (Complex.I*√x)‖ = |(p.A (Complex.I*√x)).re| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.conj_eq_iff_re.mp he.symm]
    rw [hn,log_abs]
    rfl
  regular x _ := (p.α_cont x).log (fun _ hr => p.α_ne x hr)
  growth x _ R hr := by
    refine ((p.α_deriv x hr).log (p.α_ne x (Ioo_subset_Icc_self hr))).congr_deriv ?_
    unfold ratio
    ring

end Segment
end HawkingRadiation.Uniform
