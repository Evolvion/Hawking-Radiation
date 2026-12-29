import HawkingRadiation.WaveCertBasic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # An additive residual estimate in the contractive direction -/

open Filter Set Real
open scoped Topology RealInnerProductSpace
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

/-- The real scalar product, in contrast with the bilinear matching product. -/
def proj (u v : Vec) : ℝ := ⟪u.1,v.1⟫ + ⟪u.2,v.2⟫

theorem proj_le (u v : Vec) : proj u v ≤ N u * N v :=
  (add_le_add (real_inner_le_norm u.1 v.1)
    (real_inner_le_norm u.2 v.2)).trans (norm_products u v)

theorem proj_neg (u v : Vec) : proj u (-v) = -proj u v := by
  simp only [proj,Prod.fst_neg,Prod.snd_neg,inner_neg_right]
  ring

theorem proj_add (u v w : Vec) : proj u (v+w) = proj u v + proj u w := by
  simp only [proj,Prod.fst_add,Prod.snd_add,inner_add_right]
  ring

theorem proj_sub (u v w : Vec) : proj u (v-w) = proj u v - proj u w := by
  rw [sub_eq_add_neg,proj_add,proj_neg,sub_eq_add_neg]

theorem proj_smul (v w : Vec) (y : ℝ) : proj v (y • w) = y * proj v w := by
  simp only [proj,Prod.smul_fst,Prod.smul_snd,real_inner_smul_right,mul_add]

theorem proj_smul_left (v w : Vec) (y : ℝ) : proj (y • v) w = y * proj v w := by
  simp only [proj,Prod.smul_fst,Prod.smul_snd,real_inner_smul_left,mul_add]

theorem proj_self (v : Vec) : proj v v = N v ^ 2 := by
  simp only [N_sq,proj,real_inner_self_eq_norm_sq]

theorem proj_J (v : Vec) : proj v (J v) = 0 := by
  simp only [proj,J,inner_neg_right,real_inner_comm v.1 v.2,add_neg_cancel]

theorem proj_D (v : Vec) : proj v (D v) = ‖v.2‖^2 := by
  simp only [proj,D,inner_zero_right,zero_add,real_inner_self_eq_norm_sq]

theorem proj_phase (v : Vec) (θ : ℝ) : proj v ((Complex.I*θ) • v) = 0 := by
  simp only [proj,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,Complex.inner,
    Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
  ring

theorem proj_formula (v e : Vec) (ρ δ θ : ℝ) :
    proj v (ρ • J v + δ • D v + (Complex.I*θ) • v + e) = δ * ‖v.2‖^2 + proj v e := by
  simp only [proj_add,proj_smul,proj_J,proj_D,proj_phase,mul_zero,zero_add,add_zero]

variable {v y : ℝ → Vec} {a b x r : ℝ} {d : Vec} {E : ℝ → ℝ}

theorem fst_deriv (h : HasDerivAt v d x) :
    HasDerivAt (fun z => (v z).1) d.1 x :=
  (ContinuousLinearMap.fst ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

theorem snd_deriv (h : HasDerivAt v d x) :
    HasDerivAt (fun z => (v z).2) d.2 x :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x h

theorem N_deriv_sq (h : HasDerivAt v d x) :
    HasDerivAt (fun z => N (v z)^2) (2 * proj (v x) d) x := by
  simp only [N_sq,proj,mul_add]
  exact (fst_deriv h).norm_sq.fun_add (snd_deriv h).norm_sq

theorem N_continuous : Continuous N :=
  ((continuous_fst.norm.pow 2).add (continuous_snd.norm.pow 2)).sqrt

/-- The accumulated increase of a norm is bounded by the increase of any
nondecreasing budget whose derivative dominates the radial projection.
Regularization at norm zero is removed only after integration. -/
theorem N_forward (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hE : ContinuousOn E (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : Vec, ∃ c : ℝ, HasDerivAt v d x ∧
      HasDerivAt E c x ∧ 0 ≤ c ∧ proj (v x) d ≤ N (v x) * c) :
    N (v b) ≤ N (v a) + (E b - E a) := by
  have main (ε : ℝ) (hp : 0 < ε) : √(N (v b)^2+ε) ≤ √(N (v a)^2+ε) + (E b - E a) := by
    let F (z : ℝ) := √(N (v z)^2+ε) - E z
    have hh (x : ℝ) (hx : x ∈ Ioo a b) : ∃ t, HasDerivAt F t x ∧ t ≤ 0 := by
      obtain ⟨d,c,hv',hE',hc,hd'⟩ := hd x hx
      have ht : 0 < N (v x)^2+ε := by positivity
      refine ⟨_,(((N_deriv_sq hv').add_const ε).sqrt ht.ne').sub hE',sub_nonpos.mpr ?_⟩
      have hs : N (v x) ≤ √(N (v x)^2+ε) :=
        Real.le_sqrt_of_sq_le (le_add_of_nonneg_right hp.le)
      rw [div_le_iff₀ (by positivity)]
      linarith only [hd',mul_le_mul_of_nonneg_right hs hc]
    have hF : AntitoneOn F (Icc a b) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
        ((((N_continuous.comp_continuousOn hv).pow 2).add continuousOn_const).sqrt.sub hE)
        ?_ ?_ <;> rw [interior_Icc]
      · exact fun x hx => (hh x hx).choose_spec.1.differentiableAt.differentiableWithinAt
      · intro x hx
        obtain ⟨t,ht,ht'⟩ := hh x hx
        rwa [ht.deriv]
    have h := hF (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
    unfold F at h
    linarith only [h]
  have hl (x : ℝ) : Tendsto (fun ε => √(N (v x)^2+ε)) (𝓝[>] (0:ℝ)) (𝓝 (N (v x))) := by
    have hm : Tendsto (fun ε => √(N (v x)^2+ε)) (𝓝[>] (0:ℝ)) (𝓝 √(N (v x)^2+0)) :=
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0:ℝ))
        (((tendsto_id : Tendsto (fun u : ℝ => u) (𝓝 0) (𝓝 0)).const_add (N (v x)^2)).sqrt))
    rwa [add_zero,Real.sqrt_sq (N_nonneg (v x))] at hm
  refine le_of_tendsto_of_tendsto (hl b) ((hl a).add_const _) ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε using main ε hε

theorem N_backward (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hE : ContinuousOn E (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ d : Vec, ∃ c : ℝ, HasDerivAt v d x ∧
      HasDerivAt E c x ∧ c ≤ 0 ∧ N (v x) * c ≤ proj (v x) d) :
    N (v a) ≤ N (v b) + (E a - E b) := by
  let f (z : ℝ) := -z
  have hm : MapsTo f (Icc (-b) (-a)) (Icc a b) := by
    intro x hx
    exact ⟨by linarith only [hx.2,show f x = -x from rfl],
      by linarith only [hx.1,show f x = -x from rfl]⟩
  suffices hh : N (v (f (-a))) ≤ N (v (f (-b))) + (E (f (-a)) - E (f (-b))) by
    simpa [f] using hh
  refine N_forward (a := -b) (b := -a) (v := v ∘ f) (E := E ∘ f)
    (neg_le_neg hab) (hv.comp continuous_neg.continuousOn hm)
    (hE.comp continuous_neg.continuousOn hm) ?_
  intro x hx
  obtain ⟨d,c,hv',hE',hc,hd'⟩ := hd (-x) ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
  have hx' : HasDerivAt f (-1) x := (hasDerivAt_id' x).neg
  refine ⟨_,_,hv'.scomp x hx',hE'.scomp x hx',?_,?_⟩
  · simpa only [neg_smul,one_smul,neg_nonneg] using hc
  · simp only [Function.comp_apply,neg_smul,one_smul,proj_neg,mul_neg,neg_le_neg_iff]
    exact hd'

theorem residual_forward (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hE : ContinuousOn E (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ ρ δ θ : ℝ, ∃ e : Vec, ∃ c : ℝ,
      HasDerivAt v (ρ • J (v x) + δ • D (v x) + (Complex.I*θ) • v x + e) x ∧
      HasDerivAt E c x ∧ δ ≤ 0 ∧ N e ≤ c) :
    N (v b) ≤ N (v a) + (E b - E a) := by
  apply N_forward hab hv hE
  intro x hx
  obtain ⟨ρ,δ,θ,e,c,hv',hE',hδ,he⟩ := hd x hx
  refine ⟨_,_,hv',hE',(N_nonneg _).trans he,?_⟩
  rw [proj_formula]
  exact (add_le_of_nonpos_left (mul_nonpos_of_nonpos_of_nonneg hδ (sq_nonneg _))).trans
    ((proj_le ..).trans (mul_le_mul_of_nonneg_left he (N_nonneg _)))

theorem residual_backward (hab : a ≤ b) (hv : ContinuousOn v (Icc a b))
    (hE : ContinuousOn E (Icc a b))
    (hd : ∀ x ∈ Ioo a b, ∃ ρ δ θ : ℝ, ∃ e : Vec, ∃ c : ℝ,
      HasDerivAt v (ρ • J (v x) + δ • D (v x) + (Complex.I*θ) • v x + e) x ∧
      HasDerivAt E c x ∧ 0 ≤ δ ∧ N e ≤ -c) :
    N (v a) ≤ N (v b) + (E a - E b) := by
  apply N_backward hab hv hE
  intro x hx
  obtain ⟨ρ,δ,θ,e,c,hv',hE',hδ,he⟩ := hd x hx
  refine ⟨_,_,hv',hE',neg_nonneg.mp ((N_nonneg _).trans he),?_⟩
  rw [proj_formula]
  have hp := proj_le (v x) (-e)
  rw [proj_neg,N_neg] at hp
  linarith only [mul_nonneg hδ (sq_nonneg (‖(v x).2‖)),hp,
    mul_le_mul_of_nonneg_left he (N_nonneg (v x))]

end HawkingRadiation.WaveCert
