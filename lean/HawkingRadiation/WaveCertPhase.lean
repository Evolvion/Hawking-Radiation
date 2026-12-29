import HawkingRadiation.WaveCertEnergy

/-! # Free-end data and comparison modulo a unit phase -/

open Filter Set Real
open scoped Topology RealInnerProductSpace ComplexConjugate
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

/-- Two states agree to tolerance ε after a constant rotation. -/
def Close (u v : Vec) (ε : ℝ) : Prop := ∃ z : ℂ, ‖z‖ = 1 ∧ N (z • u - v) ≤ ε

variable {u v w : Vec} {ε δ : ℝ}

theorem close_of_bound (h : N (u-v) ≤ ε) : Close u v ε :=
  ⟨1,norm_one,by rwa [one_smul]⟩

theorem Close.nonneg (h : Close u v ε) : 0 ≤ ε := by
  obtain ⟨_,_,hd⟩ := h
  exact (N_nonneg _).trans hd

theorem Close.mono (h : Close u v ε) (he : ε ≤ δ) : Close u v δ := by
  obtain ⟨z,hz,hd⟩ := h
  exact ⟨z,hz,hd.trans he⟩

theorem Close.trans (h : Close u v ε) (h' : Close v w δ) : Close u w (ε+δ) := by
  obtain ⟨y,hy,hu⟩ := h
  obtain ⟨z,hz,hv⟩ := h'
  refine ⟨z*y,by rw [norm_mul,hy,hz,mul_one],?_⟩
  have he := N_triangle (z • (y • u - v)) (z • v - w)
  rw [N_mul,hz,one_mul,smul_sub,sub_add_sub_cancel,← mul_smul] at he
  exact he.trans (add_le_add hu hv)

theorem Close.rotate (h : Close u v ε) {z : ℂ} (hz : ‖z‖ = 1) :
    Close (z • u) v ε := by
  obtain ⟨y,hy,hu⟩ := h
  refine ⟨y/z,by rw [norm_div,hz,hy,div_one],?_⟩
  rwa [← mul_smul,div_mul_cancel₀ _ (norm_pos_iff.mp (by rw [hz]; exact zero_lt_one))]

/-- Passing to a non-strict bound includes the limit of free end data
whose phases can vary without converging. -/
theorem close_of_forall (h : ∀ δ : ℝ, 0 < δ → Close u v (ε+δ)) : Close u v ε := by
  have hc : Continuous (fun z : ℂ => N (z • u - v)) :=
    N_continuous.comp ((continuous_id.smul continuous_const).sub continuous_const)
  obtain ⟨z,hz,hm⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
    ⟨1,by simp⟩ hc.continuousOn
  refine ⟨z,by simpa only [Metric.mem_sphere,dist_zero_right] using hz,?_⟩
  apply le_of_forall_pos_le_add
  intro δ hδ
  obtain ⟨y,hy,he⟩ := h δ hδ
  exact (hm (show y ∈ Metric.sphere (0:ℂ) 1 by rw [Metric.mem_sphere,dist_zero_right,hy])).trans he

/-- The state with circular polarization σ and first component one. -/
def free (σ : ℝ) : Vec := (1,Complex.I*σ)

private theorem free_norm (u : Vec) {σ : ℝ} (hs : σ^2 = 1) :
    ‖u.1 - Complex.I*σ*u.2‖^2 = N u^2 + 2*σ*wedge u.1 u.2 := by
  simp only [N_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,wedge,Complex.sub_re,
    Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im]
  linear_combination (u.2.re^2+u.2.im^2)*hs

private theorem free_dist (u : Vec) (z : ℂ) {σ : ℝ} (hs : σ^2 = 1) (hz : ‖z‖=1) :
    N (z • u - free σ)^2 = N u^2 + 2 - 2*(z*(u.1 - Complex.I*σ*u.2)).re := by
  have he (v : Vec) : N (v - free σ)^2 = N v^2 + 2 -
      2*(v.1 - Complex.I*σ*v.2).re := by
    simp only [N_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,free,
      Prod.fst_sub,Prod.snd_sub,Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,
      Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im]
    linear_combination hs
  rw [he,N_mul,hz,one_mul]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show z*u.1-Complex.I*σ*(z*u.2)=z*(u.1-Complex.I*σ*u.2) by ring]

private theorem align (x : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*x).re = ‖x‖ := by
  by_cases hx : x = 0
  · exact ⟨1,norm_one,by simp [hx]⟩
  have hn := (norm_pos_iff.mpr hx).ne'
  refine ⟨conj x / (‖x‖:ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
      div_self hn]
  rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _
    (Complex.ofReal_ne_zero.mpr hn),Complex.ofReal_re]

theorem close_free (u : Vec) {σ : ℝ} (hs : σ^2 = 1) {δ : ℝ} (hd : 0 ≤ δ)
    (hu : N u ^ 2 + 2 - 2 * √(N u ^ 2 + 2*σ*wedge u.1 u.2) ≤ δ^2) :
    Close u (free σ) δ := by
  obtain ⟨z,hz,ha⟩ := align (u.1-Complex.I*σ*u.2)
  refine ⟨z,hz,(sq_le_sq₀ (N_nonneg _) hd).mp ?_⟩
  rwa [← free_norm u hs,Real.sqrt_sq (norm_nonneg _),← ha,← free_dist u z hs hz] at hu


theorem close_free_end {l : Filter ℝ} {a b : ℝ → ℂ} {σ : ℝ}
    (h : FreeEnd l a b σ) (hs : σ^2 = 1) (hε : 0 < ε) :
    ∀ᶠ x in l, Close (a x,b x) (free σ) ε := by
  have ht : Tendsto (fun x => N (a x,b x)^2) l (𝓝 2) := by
    simpa only [N_sq,Complex.normSq_eq_norm_sq] using h.trace
  have he := (ht.add_const 2).sub ((ht.add (h.area.const_mul (2*σ))).sqrt.const_mul 2)
  rw [mul_assoc,← sq,hs,mul_one,show (2:ℝ)+2=4 by norm_num,
    show √(4:ℝ)=2 by rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,show (4:ℝ)-2*2=0 by norm_num] at he
  filter_upwards [he.eventually_lt_const (sq_pos_of_pos hε)] with x hx using
    close_free (a x,b x) hs hε.le hx.le

theorem close_limit {l : Filter ℝ} {u v : ℝ → Vec} {w : Vec}
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, Close (u x) w ε)
    (hv : Tendsto v l (𝓝 w)) (hε : 0 < ε) :
    ∀ᶠ x in l, Close (u x) (v x) ε := by
  have ht : Tendsto (fun x => N (w - v x)) l (𝓝 0) := by
    have := N_continuous.continuousAt.tendsto.comp (hv.const_sub w)
    simpa only [Function.comp_def,sub_self,N_zero] using this
  filter_upwards [hu _ (half_pos hε),ht.eventually_lt_const (half_pos hε)] with x hx hy
  exact (hx.trans (close_of_bound hy.le)).mono (add_halves ε).le

variable {g : ℝ → ℝ} {k t : ℝ} {P Q : Solution g k (Ioi t)}

def reduced (P : Solution g k (Ioi t)) (r : ℝ) : Vec :=
  (P.reducedField (t*r),P.reducedVelocity (t*r))

theorem close_col (hi : Incoming Q) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ r in 𝓝[>] (1:ℝ), Close (col Q r) (free (-1)) ε := by
  have h : Tendsto (fun r => t*r) (𝓝[>] (1:ℝ)) (𝓝[>] t) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [id_eq,mul_one] using (tendsto_nhdsWithin_of_tendsto_nhds
        (s := Ioi (1:ℝ)) ((tendsto_id (x := 𝓝 (1:ℝ))).const_mul t))
    filter_upwards [self_mem_nhdsWithin] with r hr using radius ht hr
  exact h.eventually (close_free_end hi (by norm_num) hε)

theorem close_reduced (ho : Outgoing P) (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ r in atTop, Close (reduced P r) (free 1) ε := by
  have h : Tendsto (fun r => t*r) atTop atTop := tendsto_id.const_mul_atTop ht
  exact h.eventually (close_free_end ho (by norm_num) hε)

end HawkingRadiation.WaveCert
