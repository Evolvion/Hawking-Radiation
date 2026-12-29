import HawkingRadiation.GaussianFlux

/-! Dependence of the finite radial flow on the complex frequency.
A common energy estimate applied to the flow, differences, and differences of
divided differences proves complex differentiability by the Cauchy criterion. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Complex Set Filter Metric
open scoped Topology

private def rate (B V K : ℝ) := 2/B + 4*K*V + 2*V
private def factor (B X V K : ℝ) := 2*Real.exp (rate B V K*(X-B))

private lemma factor_pos (B X V K : ℝ) : 0 < factor B X V K := by
  unfold factor
  positivity

private lemma energy_rate {B x V v K M : ℝ} {a b k f : ℂ}
    (hB : 0 < B) (hx : B ≤ x) (hv : v ∈ Icc 0 V) (hk : ‖k‖ ≤ K) (hf : ‖f‖ ≤ M) :
    2*inner ℝ a (b/x) + 2*inner ℝ b (a/x + 2*I*k*v*b + 2*I*v*f) ≤
      rate B V K*(‖a‖^2+‖b‖^2+M^2) := by
  have hp := hB.trans_le hx
  have h₀ : 0 ≤ v := hv.1
  have hV : 0 ≤ V := h₀.trans hv.2
  have hK := (norm_nonneg _).trans hk
  have hM := (norm_nonneg _).trans hf
  have h₁ (z : ℂ) : ‖z/x‖ ≤ ‖z‖/B := by
    rw [norm_div, norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hB hx
  have h₂ : ‖2*I*k*v*b‖ ≤ 2*K*V*‖b‖ := by
    simp only [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, mul_one]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    gcongr
    exact hv.2
  have h₃ : ‖2*I*v*f‖ ≤ 2*V*M := by
    simp only [norm_mul, norm_I, norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, mul_one]
    rw [show ‖(2:ℂ)‖ = 2 by norm_num]
    gcongr
    exact hv.2
  have he (z w : ℂ) : inner ℝ z w ≤ ‖z‖*‖w‖ :=
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using norm_inner_le_norm (𝕜 := ℝ) z w)
  have he₁ := (he a (b/x)).trans (mul_le_mul_of_nonneg_left (h₁ b) (norm_nonneg _))
  have he₂ := (he b (a/x+2*I*k*v*b+2*I*v*f)).trans (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (h₁ a) h₂)) h₃))
    (norm_nonneg _))
  refine (add_le_add (mul_le_mul_of_nonneg_left he₁ (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left he₂ (by norm_num : (0:ℝ) ≤ 2))).trans ?_
  unfold rate
  apply le_of_sub_nonneg
  convert (show 0 ≤ 2*((‖a‖-‖b‖)^2+M^2)/B + 4*K*V*(‖a‖^2+M^2) +
      2*V*((‖b‖-M)^2+‖a‖^2) by positivity) using 1
  ring

private lemma forced_estimate {B X V K M : ℝ} {k : ℂ} {a b f : ℝ → ℂ} {v : ℝ → ℝ}
    (hB : 0 < B) (hV : 0 ≤ V) (hM : 0 ≤ M) (hk : ‖k‖ ≤ K)
    (hv : ∀ x ∈ Ioo B X, v x ∈ Icc 0 V)
    (hf : ∀ x ∈ Ioo B X, ‖f x‖ ≤ M)
    (hc : ContinuousOn a (Icc B X)) (hd : ContinuousOn b (Icc B X))
    (h₀ : ‖a B‖^2+‖b B‖^2 ≤ M^2)
    (ha : ∀ x ∈ Ioo B X, HasDerivAt a (b x/x) x)
    (hb : ∀ x ∈ Ioo B X, HasDerivAt b (a x/x+2*I*k*v x*b x+2*I*v x*f x) x)
    {R : ℝ} (hR : R ∈ Icc B X) :
    ‖a R‖ ≤ factor B X V K*M ∧ ‖b R‖ ≤ factor B X V K*M := by
  let C := rate B V K
  let E (x : ℝ) := ‖a x‖^2+‖b x‖^2+M^2
  have he : ContinuousOn E (Icc B X) :=
    ((hc.norm.pow 2).add (hd.norm.pow 2)).add continuousOn_const
  have hdec : AntitoneOn (fun x => E x * Real.exp (-(C*x))) (Icc B X) := by
    have hc' : Continuous (fun x => Real.exp (-(C*x))) := by fun_prop
    have hder (x : ℝ) (hx : x ∈ Ioo B X) := (((ha x hx).norm_sq.add
      (hb x hx).norm_sq).add_const (M^2)).mul (((hasDerivAt_id' x).const_mul C).neg.exp)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (he.mul hc'.continuousOn)
    · rw [interior_Icc]
      exact fun x hx => (hder x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      erw [(hder x hx).deriv]
      have h := mul_le_mul_of_nonneg_right (energy_rate (a := a x) (b := b x) hB
        hx.1.le (hv x hx) hk (hf x hx)) (Real.exp_pos (-(C*x))).le
      dsimp only [C,Pi.add_apply,Pi.neg_apply] at h ⊢
      linarith only [h]
  have hK := (norm_nonneg _).trans hk
  have hC : 0 ≤ C := by unfold C rate; positivity
  have hE := hdec (left_mem_Icc.mpr (hR.1.trans hR.2)) hR hR.1
  have hstep : E R ≤ E B * Real.exp (C*(R-B)) := by
    apply le_of_mul_le_mul_right _ (Real.exp_pos (-(C*R)))
    rw [mul_assoc, ← Real.exp_add, show C*(R-B) + -(C*R) = -(C*B) by ring]
    exact hE
  have hR' : R-B ≤ 2*(X-B) := by linarith [hR.1,hR.2]
  have hh : E R ≤ (factor B X V K*M)^2 := by
    refine hstep.trans ?_
    have hb' : E B ≤ 4*M^2 := by unfold E; nlinarith
    have ht := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hR' hC)
    refine (mul_le_mul hb' ht (Real.exp_pos _).le (by positivity)).trans_eq ?_
    unfold factor C
    rw [show rate B V K*(2*(X-B)) = rate B V K*(X-B)+rate B V K*(X-B) by ring,
      Real.exp_add]
    ring
  have hpos := mul_nonneg (factor_pos B X V K).le hM
  unfold E at hh
  constructor <;> nlinarith [sq_nonneg ‖a R‖,sq_nonneg ‖b R‖,sq_nonneg M]

section
variable {B X V K : ℝ} (p : ∀ k : ℂ, LeadFlow B X k)
    {v : ℝ → ℝ} (hV : 0 ≤ V) (hv : ∀ x ∈ Ioo B X, v x ∈ Icc 0 V)
    (hp : ∀ k, (p k).v = v)
include hV hv hp

private lemma amplitude_bound {k : ℂ} (hk : ‖k‖ ≤ K) {R : ℝ} (hr : R ∈ Icc B X) :
    ‖(p k).b R‖ ≤ factor B X V K := by
  have he := forced_estimate (a := (p k).a) (b := (p k).b) (M := 1) (f := fun _ => 0)
    (p k).left hV zero_le_one hk hv (by simp) (p k).ca (p k).cb
    (by simp [(p k).a₀,(p k).b₀]) (p k).da (by
      intro x hx
      simpa only [hp,mul_zero,add_zero] using (p k).db x hx) hr
  simpa only [mul_one] using he.2

private lemma difference_bound {k z : ℂ} (hk : ‖k‖ ≤ K) (hz : ‖z‖ ≤ K)
    {R : ℝ} (hr : R ∈ Icc B X) :
    ‖(p z).b R - (p k).b R‖ ≤ factor B X V K*(‖z-k‖*factor B X V K) := by
  have hL := factor_pos B X V K
  refine (forced_estimate (a := (p z).a - (p k).a) (b := (p z).b - (p k).b)
    (f := fun x => (z-k)*(p z).b x)
    (M := ‖z-k‖*factor B X V K) (p k).left hV (by positivity) hk hv ?_
    ((p z).ca.sub (p k).ca) ((p z).cb.sub (p k).cb) ?_ ?_ ?_ hr).2
  · intro x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (amplitude_bound p hV hv hp hz (Ioo_subset_Icc_self hx))
      (norm_nonneg _)
  · simp [(p k).a₀,(p k).b₀,(p z).a₀,(p z).b₀]
    positivity
  · intro x hx
    refine (((p z).da x hx).sub ((p k).da x hx)).congr_deriv ?_
    simp only [Pi.sub_apply,sub_div]
  · intro x hx
    refine (((p z).db x hx).sub ((p k).db x hx)).congr_deriv ?_
    simp only [Pi.sub_apply,sub_div,hp]
    ring

private def slopeA (p : ∀ k : ℂ, LeadFlow B X k) (k z : ℂ) (x : ℝ) :=
  ((p z).a x-(p k).a x)/(z-k)

private def slopeB (p : ∀ k : ℂ, LeadFlow B X k) (k z : ℂ) (x : ℝ) :=
  ((p z).b x-(p k).b x)/(z-k)

omit hV hv hp in
private lemma da_slope (k z : ℂ) {x : ℝ} (hx : x ∈ Ioo B X) :
    HasDerivAt (slopeA p k z) (slopeB p k z x/x) x := by
  refine ((((p z).da x hx).sub ((p k).da x hx)).div_const (z-k)).congr_deriv ?_
  unfold slopeB
  ring

omit hV hv in
private lemma db_slope {k z : ℂ} (hz : z ≠ k) {x : ℝ} (hx : x ∈ Ioo B X) :
    HasDerivAt (slopeB p k z)
      (slopeA p k z x/x + 2*I*k*v x*slopeB p k z x + 2*I*v x*(p z).b x) x := by
  refine ((((p z).db x hx).sub ((p k).db x hx)).div_const (z-k)).congr_deriv ?_
  unfold slopeA slopeB
  rw [hp,hp,div_eq_iff (sub_ne_zero.mpr hz)]
  have he := sub_ne_zero.mpr hz
  field_simp
  ring

private lemma slope_bound {k z w : ℂ} (hk : ‖k‖ ≤ K) (hz : ‖z‖ ≤ K) (hw : ‖w‖ ≤ K)
    (hzk : z ≠ k) (hwk : w ≠ k) :
    ‖slopeA p k z X - slopeA p k w X‖ ≤ (factor B X V K)^3 * ‖z-w‖ := by
  have hL := factor_pos B X V K
  let L := factor B X V K
  rw [show (factor B X V K)^3 * ‖z-w‖ = L*(L*(‖z-w‖*L)) by unfold L; ring]
  refine (forced_estimate (a := slopeA p k z - slopeA p k w)
    (b := slopeB p k z - slopeB p k w) (f := fun x => (p z).b x - (p w).b x)
    (M := L*(‖z-w‖*L)) (p k).left hV (by unfold L; positivity) hk hv
    (fun _ hx => difference_bound p hV hv hp hw hz (Ioo_subset_Icc_self hx)) ?_ ?_ ?_ ?_ ?_
    (right_mem_Icc.mpr (p k).order)).1
  · exact (((p z).ca.sub (p k).ca).div_const _).sub (((p w).ca.sub (p k).ca).div_const _)
  · exact (((p z).cb.sub (p k).cb).div_const _).sub (((p w).cb.sub (p k).cb).div_const _)
  · simp [slopeA,slopeB,(p k).a₀,(p k).b₀,(p z).a₀,(p z).b₀,(p w).a₀,(p w).b₀]
    positivity
  · intro x hx
    refine ((da_slope p k z hx).sub (da_slope p k w hx)).congr_deriv ?_
    simp only [Pi.sub_apply,sub_div]
  · intro x hx
    refine ((db_slope p hp hzk hx).sub (db_slope p hp hwk hx)).congr_deriv ?_
    simp only [Pi.sub_apply,sub_div]
    ring

/-- Entire dependence of the terminal amplitude on the frequency, assuming
only the finite flow equations on a common bounded optical density. -/
theorem terminal_differentiable : Differentiable ℂ (fun k => (p k).a X) := by
  let A (k : ℂ) := (p k).a X
  intro k
  let K := ‖k‖+1
  let C := (factor B X V K)^3
  have hc : 0 < C := pow_pos (factor_pos _ _ _ _) _
  have hcauchy : Cauchy (map (slope A k) (𝓝[≠] k)) := by
    refine Metric.cauchy_iff.mpr ⟨inferInstance, ?_⟩
    intro ε hε
    let δ := min 1 (ε/(2*C))
    have hδ : 0 < δ := by unfold δ; positivity
    have hu : ball k δ ∩ {k}ᶜ ∈ 𝓝[≠] k :=
      inter_mem (nhdsWithin_le_nhds (ball_mem_nhds k hδ)) self_mem_nhdsWithin
    have hK {z : ℂ} (hz : z ∈ ball k δ) : ‖z‖ ≤ K := by
      have hh := (mem_ball.mp hz).trans_le (min_le_left _ _)
      rw [dist_eq_norm] at hh
      unfold K
      linarith [norm_le_norm_sub_add z k]
    refine ⟨_, image_mem_map hu, ?_⟩
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [dist_eq_norm, slope_def_field, slope_def_field]
    refine (slope_bound p hV hv hp (by unfold K; linarith : ‖k‖ ≤ K)
      (hK hz.1) (hK hw.1) (mem_compl_singleton_iff.mp hz.2)
      (mem_compl_singleton_iff.mp hw.2)).trans_lt ?_
    have ht : dist z w < ε/C := by
      linarith [dist_triangle z k w, dist_comm w k,
        (mem_ball.mp hz.1).trans_le (min_le_right _ _),
        (mem_ball.mp hw.1).trans_le (min_le_right _ _),
        show ε/(2*C) = ε/C/2 by ring]
    rw [dist_eq_norm] at ht
    exact (lt_div_iff₀' hc).mp ht
  obtain ⟨d,hd⟩ := CompleteSpace.complete hcauchy
  exact (hasDerivAt_iff_tendsto_slope.mpr (show Tendsto (slope A k) (𝓝[≠] k) (𝓝 d)
    from hd)).differentiableAt

end
end HawkingRadiation.Uniform
