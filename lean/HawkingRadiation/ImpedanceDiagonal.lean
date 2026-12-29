import HawkingRadiation.ImpedanceLimit
import HawkingRadiation.ImpedanceLeft

/-! Spectral representation of the diagonal by the decaying solution
and the regular left mode, with no supplied lead sequence or limit. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {a b k t x r : ℝ} {g N φ : ℝ → ℝ}

theorem diagonal_transform {K : ℝ → ℝ} (hx : 0 < x)
    (hp : ∀ k, 0 < k → 0 ≤ K k)
    (hi : IntegrableOn (fun k => k^2*K k/(k^2+x)) (Ioi 0)) :
    Heat.laplace (Heat.diagonal K) x = 2/π*(∫ k in Ioi 0, k^2*K k/(k^2+x)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (k u : ℝ) := exp (-(x+k^2)*u)*(k^2*K k)
  have he (k : ℝ) : (∫ u in Ioi 0, F k u) = k^2*K k/(k^2+x) := by
    unfold F
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr (by positivity)),
      mul_zero,exp_zero,add_comm (k^2)]
    field_simp
  have hm : AEStronglyMeasurable (fun k => k^2*K k) μ := by
    have hu : Measurable (fun k : ℝ => k^2+x) := by fun_prop
    refine (hi.1.mul hu.aestronglyMeasurable).congr (.of_forall fun k => ?_)
    exact div_mul_cancel₀ _ (by positivity)
  have hf : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hm' : Measurable (fun z : ℝ × ℝ => exp (-(x+z.1^2)*z.2)) := by fun_prop
    refine (integrable_prod_iff (hm'.aestronglyMeasurable.mul hm.comp_fst)).2 ⟨?_,?_⟩
    · exact .of_forall fun k => (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr
        (show 0 < x+k^2 by positivity)) 0).mul_const (k^2*K k)
    · refine hi.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      rw [← he]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      exact (Real.norm_of_nonneg (mul_nonneg (exp_pos _).le
        (mul_nonneg (sq_nonneg _) (hp k hk)))).symm
  have hh (u : ℝ) : exp (-(x*u)) * Heat.diagonal K u =
      2/π*(∫ k in Ioi 0, F k u) := by
    unfold Heat.diagonal
    rw [mul_left_comm,← integral_const_mul]
    congr 1
    apply setIntegral_congr_fun measurableSet_Ioi
    intro k _
    simp only [F]
    rw [show -(x+k^2)*u = -(x*u)+(-u*k^2) by ring,exp_add]
    ring
  unfold Heat.laplace
  simp_rw [hh]
  rw [integral_const_mul,← integral_integral_swap hf]
  unfold μ
  simp_rw [he]

def resolventU (g : ℝ → ℝ) (a : ℝ) (N : ℝ → ℝ) (x : ℝ) :=
  U (optical g) a (√x) (√x*Heat.laplace (Heat.diagonal N) x)

def resolventQ (g : ℝ → ℝ) (a : ℝ) (N : ℝ → ℝ) (x : ℝ) :=
  Q (optical g) a (√x) (√x*Heat.laplace (Heat.diagonal N) x)

namespace SpectrumData
variable (h : SpectrumData g t a N)

include h

theorem diagonal_limit (hr : a ≤ r)
    (hφ : ∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u r = φ k)
    (hx : 0 < x) :
    Tendsto (fun b => (Z (optical g) a b r (Complex.I*√x)).re) atTop
      (𝓝 (√x*Heat.laplace (Heat.diagonal (fun k => N k*φ k^2)) x)) := by
  have hs := Real.sqrt_pos.mpr hx
  have hi := (h.fatou hs hr hφ).1
  have he := h.z_limit hr hφ hs
  rw [Real.sq_sqrt hx.le] at hi he
  rw [diagonal_transform hx (fun k hk => mul_nonneg (h.pos hk).le (sq_nonneg _))
    (by simpa only [mul_assoc] using hi)]
  simpa only [mul_assoc,show 2*√x/π = √x*(2/π) by ring] using he

theorem wall_limit (hx : 0 < x) :
    Tendsto (fun b => trace (optical g) a b (√x)) atTop
      (𝓝 (√x*Heat.laplace (Heat.diagonal N) x)) := by
  have hf (k : ℝ) (_ : 0 < k) : ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u a = 1 := by
    obtain ⟨w,hw⟩ := h.reflect_wave k
    exact ⟨w,hw,hw.1⟩
  simpa only [trace,one_pow,mul_one] using h.diagonal_limit le_rfl (φ := fun _ => 1) hf hx

theorem solution_limit (hx : 0 < x) (r : ℝ) :
    Tendsto (fun b => U (optical g) a (√x) (trace (optical g) a b (√x)) r)
      atTop (𝓝 (resolventU g a N x r)) := by
  have hc : Continuous (fun d => U (optical g) a (√x) d r) := by
    unfold U negPair combine
    simp only
    fun_prop
  exact hc.continuousAt.tendsto.comp (h.wall_limit hx)

theorem solution_bounds (hx : 0 < x) (hr : a ≤ r) :
    0 ≤ resolventU g a N x r ∧ resolventU g a N x r ≤ 1/(√x*r^2) := by
  have hs := Real.sqrt_pos.mpr hx
  have he := h.solution_limit hx r
  constructor
  · apply ge_of_tendsto he
    filter_upwards [eventually_ge_atTop r] with b hb
    exact ((segment h.speed h.start (hr.trans hb)).lead hs).field_pos ⟨hr,hb⟩ |>.le
  · apply le_of_tendsto he
    filter_upwards [eventually_ge_atTop r] with b hb
    have hu := (segment h.speed h.start (hr.trans hb)).lead hs
    have hd := hu.diagonal_le (r := r) ⟨hr,hb⟩
    rw [Real.sqrt_sq hs.le] at hd
    exact le_trans (le_div_self (hu.field_pos ⟨hr,hb⟩).le (hu.flux_pos ⟨hr,hb⟩)
      (hu.flux_le ⟨hr,hb⟩)) hd

theorem decaying (hx : 0 < x) :
    Heat.Decaying a (optical g) (resolventU g a N x) (resolventQ g a N x) x := by
  have hs := Real.sqrt_pos.mpr hx
  have hb (r : ℝ) (hr : a ≤ r) := segment h.speed h.start (hr.trans (lt_add_one r).le)
  have hc (r : ℝ) : Icc a (r+1) ∈ 𝓝[Ici a] r :=
    inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iic_mem_nhds (lt_add_one r)))
  refine ⟨h.speed.radius_pos h.start,hx,fun _ hr =>
    (inv_pos.mpr (h.speed.pos (h.start.trans hr))).le,?_,?_,?_,?_,startQ _ _ _ _,?_⟩
  · intro r hr
    exact ((hb r hr).cU _ _ r ⟨hr,(lt_add_one r).le⟩).mono_of_mem_nhdsWithin (hc r)
  · intro r hr
    exact ((hb r hr).cQ _ _ r ⟨hr,(lt_add_one r).le⟩).mono_of_mem_nhdsWithin (hc r)
  · intro r hr
    exact (hb r hr.le).dU hs _ ⟨hr,lt_add_one r⟩
  · intro r hr
    unfold resolventU resolventQ
    simpa only [Real.sq_sqrt hx.le] using
      (hb r hr.le).dQ hs (√x*Heat.laplace (Heat.diagonal N) x) (r := r) ⟨hr,lt_add_one r⟩
  · have he := (tendsto_const_nhds (x := (1:ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).const_mul_atTop hs)
    exact squeeze_zero' ((eventually_ge_atTop a).mono fun _ hr => (h.solution_bounds hx hr).1)
      ((eventually_ge_atTop a).mono fun _ hr => (h.solution_bounds hx hr).2) he

omit h in
theorem wall_repr (hx : 0 < x) :
    resolventU g a N x a = Heat.laplace (Heat.diagonal N) x := by
  rw [resolventU,startU,mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hx).ne']

theorem diagonal_identity (hr : a ≤ r)
    (hφ : ∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u r = φ k)
    (hx : 0 < x) :
    resolventU g a N x r * leftU (optical g) a x r =
      Heat.laplace (Heat.diagonal (fun k => N k * φ k ^ 2)) x := by
  have he := (h.diagonal_limit hr hφ hx).div_const (√x)
  rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hx).ne'] at he
  refine tendsto_nhds_unique ((h.solution_limit hx r).mul_const _) (he.congr' ?_)
  filter_upwards [eventually_ge_atTop r] with b hb
  exact (segment h.speed h.start (hr.trans hb)).diagonal_neg hx ⟨hr,hb⟩

theorem diagonal_repr (hr : a ≤ r)
    (hφ : ∀ k, 0 < k → ∃ w : Wave g k (Ioi t), Reflecting w a ∧ w.u r = φ k)
    (hx : 0 < x) :
    ∃ u q, Heat.Decaying a (optical g) u q x ∧ u a = Heat.laplace (Heat.diagonal N) x ∧
      u r * leftU (optical g) a x r =
        Heat.laplace (Heat.diagonal (fun k => N k * φ k ^ 2)) x :=
  ⟨_,_,h.decaying hx,wall_repr hx,h.diagonal_identity hr hφ hx⟩

theorem represents : Heat.Represents a (optical g) (Heat.diagonal N) :=
  fun _ hx => ⟨_,_,h.decaying hx,wall_repr hx⟩

end SpectrumData
end HawkingRadiation.Uniform.Weyl
