import HawkingRadiation.SlabMultiplier

/-! # A signed two-band test for the remaining Planck multiplier

The test has Gaussian integral at most one for every positive damping
and at most zero for damping above α. Its integral against the remaining
Planck multiplier is strictly positive. Subtracting a multiple of this
test therefore records a uniform, quantitative gain after multiplication.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Heat.Slab

variable {α K ε a b x y u z : ℝ} {m f : ℝ → ℝ}

def band (x : ℝ) := (Ioc x (x+1)).indicator (fun _ => (1:ℝ))

private theorem band_bound (hx : 0 < x) (hc : ContinuousOn m (Ioi 0))
    (h : ∀ k ∈ Ioc x (x+1), m k ∈ Icc a b) :
    IntegrableOn (fun k => band x k * m k) (Ioi 0) ∧
    (∫ k in Ioi 0, band x k * m k) ∈ Icc a b := by
  have hs : Ioc x (x+1) ⊆ Ioi 0 := fun _ hk => hx.trans hk.1
  have hi := (hc.mono (show Icc x (x+1) ⊆ Ioi 0 from fun _ hk => hx.trans_le hk.1)
    ).integrableOn_Icc (μ := volume) |>.mono_set Ioc_subset_Icc_self
  have he (v : ℝ) : (∫ _ in Ioc x (x+1), v) = v := by
    rw [setIntegral_const,Real.volume_real_Ioc,add_sub_cancel_left,max_eq_left zero_le_one,
      one_smul]
  simp only [band,← indicator_mul_left,one_mul,setIntegral_indicator measurableSet_Ioc,
    inter_eq_right.mpr hs]
  refine ⟨((integrable_indicator_iff measurableSet_Ioc).mpr hi).integrableOn,?_,?_⟩
  · exact (he a).symm.le.trans (setIntegral_mono_on (integrableOn_const (by simp)) hi
      measurableSet_Ioc (fun k hk => (h k hk).1))
  · exact (setIntegral_mono_on hi (integrableOn_const (by simp)) measurableSet_Ioc
      (fun k hk => (h k hk).2)).trans (he b).le

def signed (K ε k : ℝ) := band K k - ε * band 1 k

private theorem signed_bound (hK : 0 < K) (hε : 0 < ε) (hc : ContinuousOn m (Ioi 0))
    (h : ∀ k ∈ Ioc K (K+1), m k ∈ Icc a b) (h' : ∀ k ∈ Ioc 1 2, m k ∈ Icc x y) :
    IntegrableOn (fun k => signed K ε k * m k) (Ioi 0) ∧
    (∫ k in Ioi 0, signed K ε k * m k) ∈ Icc (a-ε*y) (b-ε*x) := by
  obtain ⟨hi,hl,hr⟩ := band_bound hK hc h
  obtain ⟨hj,hl',hr'⟩ := band_bound (x := 1) zero_lt_one hc
    (a := x) (b := y) (by norm_num at h' ⊢; exact h')
  have he (k : ℝ) : signed K ε k * m k = band K k * m k - ε*(band 1 k * m k) := by
    rw [signed,sub_mul,mul_assoc]
  simp_rw [he]
  rw [integral_sub hi (hj.const_mul _),integral_const_mul]
  exact ⟨hi.sub (hj.const_mul _), sub_le_sub hl (mul_le_mul_of_nonneg_left hr' hε.le),
    sub_le_sub hr (mul_le_mul_of_nonneg_left hl' hε.le)⟩

private theorem test_heat (hK : 2 < K) (hu : 0 < u) (hε : ε = exp (-(K^2-4)*α)) :
    IntegrableOn (fun k => signed K ε k * exp (-u*k^2)) (Ioi 0) ∧
    (∫ k in Ioi 0, signed K ε k * exp (-u*k^2)) ≤ 1 ∧
    (α ≤ u → (∫ k in Ioi 0, signed K ε k * exp (-u*k^2)) ≤ 0) := by
  have hK' : 0 < K := by linarith
  have hε' : 0 < ε := hε.symm ▸ exp_pos _
  obtain ⟨hi,_,hb⟩ := signed_bound hK' hε' (m := fun k => exp (-u*k^2))
    (a := 0) (b := exp (-u*K^2)) (x := exp (-u*4)) (y := 1) (by fun_prop)
    (fun k hk => ⟨(exp_pos _).le,exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hK'.le hk.1.le _) (by linarith))⟩)
    (fun k hk => ⟨exp_le_exp.mpr (mul_le_mul_of_nonpos_left
      (by nlinarith [hk.1,hk.2]) (by linarith)),exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _))⟩)
  refine ⟨hi,hb.trans ((sub_le_self _ (by positivity)).trans (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))),fun h => hb.trans ?_⟩
  rw [sub_nonpos,hε,← exp_add,exp_le_exp]
  linarith only [mul_nonneg (by nlinarith : 0 ≤ K^2-4) (sub_nonneg.mpr h)]

private theorem test_planck (hK : 2 < K) (hε : 0 < ε) :
    IntegrableOn (fun k => signed K ε k * remainder k) (Ioi 0) ∧
    exp (-(K+1))-ε ≤ ∫ k in Ioi 0, signed K ε k * remainder k := by
  have hK' : 0 < K := by linarith
  obtain ⟨hi,hb,_⟩ := signed_bound hK' hε remainder_continuous
    (a := exp (-(K+1))) (b := 1) (x := 0) (y := 1)
    (fun k hk => ⟨(exp_le_exp.mpr (neg_le_neg hk.2)).trans (remainder_lower (hK'.trans hk.1)),
      (remainder_multiplier.bound k (hK'.trans hk.1)).2⟩)
    (fun k hk => remainder_multiplier.bound k (zero_lt_one.trans hk.1))
  rw [mul_one] at hb
  exact ⟨hi,hb⟩

theorem strict_multiplier (hα : 0 < α) : ∃ c > 0, ∀ {f : ℝ → ℝ} {z : ℝ},
    0 ≤ z → Positive f → IntegrableOn (fun k => f k * remainder k) (Ioi 0) →
    (∀ u, 0 < u → u ≤ α → z ≤ ∫ k in Ioi 0, f k * exp (-u*k^2)) →
    c*z ≤ ∫ k in Ioi 0, f k * remainder k := by
  let K := 4 + 4/α
  have hK : 2 < K := by unfold K; linarith [show 0 < 4/α by positivity]
  let ε := exp (-(K^2-4)*α)
  have hε : 0 < ε := exp_pos _
  have h₀ : 0 < exp (-(K+1))-ε := by
    rw [sub_pos,exp_lt_exp]
    have he : α*(K-4) = 4 := by unfold K; field_simp; ring
    linarith only [congrArg (fun z => z * (K+4)) he, hK, hα]
  refine ⟨_,h₀,?_⟩
  intro f z hz hf hi hm
  let g := fun k => f k - z*signed K ε k
  have hg : Positive g := by
    intro u hu
    obtain ⟨hj,h₁,h₂⟩ := test_heat (α := α) hK hu (ε := ε) rfl
    obtain ⟨hj',h₃⟩ := hf u hu
    simp only [g,sub_mul,mul_assoc z]
    rw [integral_sub hj' (hj.const_mul z),integral_const_mul,sub_nonneg]
    refine ⟨hj'.sub (hj.const_mul _),?_⟩
    rcases le_total u α with hh|hh
    · exact (mul_le_of_le_one_right hz h₁).trans (hm u hu hh)
    · exact (mul_nonpos_of_nonneg_of_nonpos hz (h₂ hh)).trans h₃
  obtain ⟨hj,hb⟩ := test_planck hK hε
  have ht := remainder_multiplier.preserve hg
  have he (k : ℝ) : g k * remainder k = f k * remainder k - z*(signed K ε k * remainder k) := by
    unfold g; ring
  simp_rw [he] at ht
  have hu := ht.undamped (hi.sub (hj.const_mul z))
  rw [integral_sub hi (hj.const_mul z),integral_const_mul] at hu
  rw [mul_comm _ z]
  exact (mul_le_mul_of_nonneg_left hb hz).trans (sub_nonneg.mp hu)

end HawkingRadiation.Heat.Slab
