import HawkingRadiation.FiniteFlowReal

/-! The limiting quadratic forms of a fundamental pair at the horizon
and at infinity. Normalizing these forms constructs actual free-end waves. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {g : ℝ → ℝ} {a b k t x : ℝ}

theorem horizon_energy (ht : 0 < t) (w : Wave g k (Ioi t)) :
    ∃ L, Tendsto w.energy (𝓝[>] t) (𝓝 L) := by
  let a := t+1
  have ha : t < a := by unfold a; linarith
  have he := w.contraction (convex_Ioi t) (Ioi_subset_Ioi ht.le)
  have he' := w.inward_contraction (convex_Ioi t) (Ioi_subset_Ioi ht.le)
  refine ⟨_,he.tendsto_nhdsGT ⟨a^4*w.energy a/t^4,?_⟩⟩
  rintro _ ⟨r,hr,rfl⟩
  change w.energy r ≤ _
  rw [le_div_iff₀ (pow_pos ht 4),mul_comm]
  rcases le_total r a with h|h
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le (le_of_lt hr) 4)
      (w.energy_nonneg r)).trans (he' hr ha h)
  · exact mul_le_mul (pow_le_pow_left₀ ht.le ha.le 4) (he ha hr h)
      (w.energy_nonneg r) (by positivity)

theorem infinity_energy (hg : Speed g t) (hk : 0 < k) (w : Wave g k (Ioi t)) :
    ∃ L, Tendsto w.freeEnergy atTop (𝓝 L) := by
  let F (r : ℝ) := log (1+w.freeEnergy r)
  have hp (r : ℝ) : 0 < 1+w.freeEnergy r := by unfold Wave.freeEnergy; positivity
  have hd {r : ℝ} (hr : t < r) := ((w.dfreeEnergy hg hk hr).const_add 1).log (hp r).ne'
  let a := t+1
  have ha : t < a := by unfold a; linarith
  have hi : IntegrableOn (deriv F) (Ioi a) := by
    refine ((hg.density_integrable ha).div_const k).mono'
      (measurable_deriv F).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have hr' := ha.trans hr
    have h := hg.radius_pos hr'
    have hh := hp r
    have he : |2*w.Y r*w.Z r| ≤ 1+w.freeEnergy r := by
      unfold Wave.freeEnergy
      rw [abs_le]
      constructor <;> nlinarith [sq_nonneg (w.Y r-w.Z r),sq_nonneg (w.Y r+w.Z r)]
    unfold F
    rw [Real.norm_eq_abs,(hd hr').deriv,abs_div,abs_of_pos hh,abs_div,abs_of_pos (mul_pos hk h),
      abs_mul,density]
    field_simp
    simpa only [mul_comm] using mul_le_mul_of_nonneg_right he (abs_nonneg (deriv g r))
  have hl := tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi
    (f := F) (fun _ hr => (hd (ha.trans hr)).differentiableAt.hasDerivAt) hi
  refine ⟨exp (atTop.limUnder F)-1,((continuous_exp.continuousAt.tendsto.comp hl).sub_const 1).congr ?_⟩
  intro r
  unfold F
  rw [Function.comp_apply,exp_log (hp r)]
  ring

private abbrev W (g : ℝ → ℝ) (k t : ℝ) := Wave g k (Ioi t)

private def E (U V : W g k t → ℝ → ℝ) (w : W g k t) (r : ℝ) :=
  U w r^2+V w r^2

private def area (U V : W g k t → ℝ → ℝ) (p q : W g k t) (r : ℝ) :=
  U p r*V q r-V p r*U q r

private lemma gram {l : Filter ℝ} [l.NeBot] (U V : W g k t → ℝ → ℝ)
    (hu : ∀ p q : W g k t, ∀ x y r, U (p.combine q x y) r = x*U p r+y*U q r)
    (hv : ∀ p q : W g k t, ∀ x y r, V (p.combine q x y) r = x*V p r+y*V q r)
    (he : ∀ w, ∃ L, Tendsto (E U V w) l (𝓝 L))
    (p q : W g k t) {δ ε : ℝ} (hδ : δ ≠ 0) (hε : ε^2 = 1)
    (h : Tendsto (area U V p q) l (𝓝 δ)) :
    ∃ z w : W g k t, Tendsto (E U V z) l (𝓝 1) ∧ Tendsto (E U V w) l (𝓝 1) ∧
      Tendsto (area U V z w) l (𝓝 ε) := by
  obtain ⟨A,hA⟩ := he p
  obtain ⟨B,hB⟩ := he q
  obtain ⟨D,hD⟩ := he (p.combine q 1 1)
  let C := (D-A-B)/2
  let dot (r : ℝ) := U p r*U q r+V p r*V q r
  have hC : Tendsto dot l (𝓝 C) := by
    refine (((hD.sub hA).sub hB).div_const 2).congr ?_
    intro r
    unfold E dot
    rw [hu,hv]
    ring
  have hdet : A*B-C^2 = δ^2 := by
    refine tendsto_nhds_unique ((hA.mul hB).sub (hC.pow 2)) ((h.pow 2).congr ?_)
    intro r
    unfold E dot area
    ring
  have h₀ : 0 ≤ A := ge_of_tendsto hA (.of_forall fun r => by unfold E; positivity)
  have hpos : 0 < A := by
    by_contra! hh
    rw [le_antisymm hh h₀] at hdet
    nlinarith [sq_pos_of_ne_zero hδ,sq_nonneg C]
  let s := √A
  have hs : 0 < s := sqrt_pos.mpr hpos
  have hs' : s^2 = A := sq_sqrt hpos.le
  let z := p.combine p (1/s) 0
  let w := p.combine q (-(ε*C)/(δ*s)) (ε*s/δ)
  refine ⟨z,w,?_,?_,?_⟩
  · have hh := hA.div_const (s^2)
    rw [hs',div_self hpos.ne'] at hh
    refine hh.congr ?_
    intro r
    unfold z E
    rw [hu,hv,← hs']
    field_simp
    ring
  · let α := -(ε*C)/(δ*s)
    let β := ε*s/δ
    have hh := ((hA.const_mul (α^2)).add (hC.const_mul (2*α*β))).add (hB.const_mul (β^2))
    have ht : α^2*A+2*α*β*C+β^2*B = 1 := by
      unfold α β
      field_simp
      rw [hε,hs',← hdet,show s^4=A^2 by rw [← hs']; ring]
      ring
    rw [ht] at hh
    refine hh.congr ?_
    intro r
    unfold w E dot α β
    rw [hu,hv]
    ring
  · have hh := h.const_mul (ε/δ)
    rw [div_mul_cancel₀ _ hδ] at hh
    refine hh.congr ?_
    intro r
    unfold area z w
    rw [hu,hv,hu,hv]
    field_simp
    ring

private theorem fundamental (hg : Speed g t) (k : ℝ) :
    ∃ p q : Wave g k (Ioi t), ∀ r > t, p.wronskian q r = (t+1)^2 := by
  have ha : t < t+1 := by linarith
  obtain ⟨p,hp,hp'⟩ := real_wave hg ha k 1 0
  obtain ⟨q,hq,hq'⟩ := real_wave hg ha k 0 1
  refine ⟨p,q,?_⟩
  intro r hr
  rw [p.wronskian_eq q (convex_Ioi t) (Ioi_subset_Ioi hg.start) hr ha]
  simp [Wave.wronskian,hp,hp',hq,hq']

/-- Existence of a unit incoming wave at the horizon. No frequency
regularity or phase choice is required. -/
theorem exists_incoming (hg : Speed g t) (ht : 0 < t) (k : ℝ) :
    ∃ Q : Solution g k (Ioi t), Incoming Q := by
  obtain ⟨p,q,hd⟩ := fundamental hg k
  have htend : Tendsto (area Wave.u Wave.v p q) (𝓝[>] t) (𝓝 ((t+1)^2/t^2)) := by
    have hu : Tendsto (fun r : ℝ => r) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
    refine ((tendsto_const_nhds (x := (t+1)^2)).div (hu.pow 2)
      (pow_pos ht 2).ne').congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [Pi.div_apply,← hd r hr,Wave.wronskian,mul_div_cancel_left₀ _
      (pow_pos (hg.radius_pos hr) 2).ne']
    rfl
  obtain ⟨z,w,hz,hw,he⟩ := gram Wave.u Wave.v (fun _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ => rfl) (horizon_energy ht) p q (ε := -1)
    (by positivity) (by norm_num) htend
  refine ⟨⟨z,w⟩,?_,he.congr (fun r => ?_)⟩
  have hh := hz.add hw
  rw [show (1:ℝ)+1=2 by norm_num] at hh
  refine hh.congr ?_
  intro r
  simp only [E,Solution.field,Solution.velocity,Complex.normSq_apply]
  ring
  simp only [area,wedge,Solution.field,Solution.velocity]
  ring

/-- Existence of a unit outgoing wave at infinity from integrability of
the reduced potential. -/
theorem exists_outgoing (hg : Speed g t) (hk : 0 < k) :
    ∃ P : Solution g k (Ioi t), Outgoing P := by
  obtain ⟨p,q,hd⟩ := fundamental hg k
  have htend : Tendsto (area Wave.Y Wave.Z p q) atTop (𝓝 ((t+1)^2)) := by
    refine (tendsto_const_nhds (x := (t+1)^2)).congr' ?_
    filter_upwards [eventually_gt_atTop t] with r hr
    rw [← hd r hr]
    unfold area Wave.Y Wave.Z Wave.wronskian
    ring
  have hu (z w : Wave g k (Ioi t)) (x y r : ℝ) :
      (z.combine w x y).Y r = x*z.Y r+y*w.Y r := by
    simp only [Wave.Y,Wave.combine]
    ring
  have hv (z w : Wave g k (Ioi t)) (x y r : ℝ) :
      (z.combine w x y).Z r = x*z.Z r+y*w.Z r := by
    simp only [Wave.Z,Wave.combine]
    ring
  obtain ⟨z,w,hz,hw,he⟩ := gram Wave.Y Wave.Z hu hv (infinity_energy hg hk) p q
    (ε := 1) (pow_pos (show 0 < t+1 by linarith [hg.start]) 2).ne' (by norm_num) htend
  refine ⟨⟨z,w⟩,?_,he.congr (fun r => ?_)⟩
  have hh := hz.add hw
  rw [show (1:ℝ)+1=2 by norm_num] at hh
  refine hh.congr ?_
  intro r
  simp only [E,Solution.reducedField,Solution.reducedVelocity,Complex.normSq_apply]
  ring
  simp only [area,wedge,Solution.reducedField,Solution.reducedVelocity]
  ring

end HawkingRadiation.Uniform
