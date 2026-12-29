import HawkingRadiation.ImpedanceLead
import HawkingRadiation.Scattering
import HawkingRadiation.HotPhysicalExterior

/-! The real boundary density is the inverse terminal energy times the
square of the reflecting field. The shear at the truncation disappears
as the truncation radius tends to infinity. -/
noncomputable section
namespace HawkingRadiation.Uniform.Weyl

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {a b k t r : ℝ} {g : ℝ → ℝ} {w : Wave g k (Ioi t)}
  {P : Solution g k (Ioi t)}

abbrev optical (g : ℝ → ℝ) (r : ℝ) := (g r)⁻¹

theorem segment (hg : Speed g t) (ha : t < a) (hab : a ≤ b) :
    Segment a b (optical g) :=
  ⟨hg.radius_pos ha,hab,fun _ hr => ((hg.diff (ha.trans_le hr.1)).continuousAt.inv₀
    (hg.pos (ha.trans_le hr.1)).ne').continuousWithinAt,
   fun _ hr => (inv_pos.mpr (hg.pos (ha.trans hr.1))).le⟩

def embed (w : Wave g k (Ioi t)) : Pair :=
  ⟨fun r => w.u r,fun r => ↑(r^2*w.v r : ℝ)⟩

theorem radial (hg : Speed g t) (ha : t < a) (w : Wave g k (Ioi t)) :
    ODE (optical g) a b k (embed w) := by
  refine ⟨fun _ hr => (w.du (ha.trans_le hr.1)).ofReal_comp.continuousAt.continuousWithinAt,
    fun _ hr => (w.dflux (ha.trans_le hr.1)).ofReal_comp.continuousAt.continuousWithinAt,
    ?_,?_⟩
  · intro r hr
    refine (w.du (ha.trans hr.1)).ofReal_comp.congr_deriv ?_
    have hp := Complex.ofReal_ne_zero.mpr (hg.radius_pos (ha.trans hr.1)).ne'
    have hq := Complex.ofReal_ne_zero.mpr (hg.pos (ha.trans hr.1)).ne'
    simp only [embed,optical]
    push_cast
    field_simp
  · intro r hr
    refine (w.dflux (ha.trans hr.1)).ofReal_comp.congr_deriv ?_
    simp only [embed,optical]
    push_cast
    ring

theorem left_real (hg : Speed g t) (ha : t < a) (hw : Reflecting w a) (hr : r ∈ Icc a b) :
    (L (optical g) a k).u r = w.u r ∧ (L (optical g) a k).p r = ↑(r^2*w.v r : ℝ) := by
  have h := segment hg ha (hr.1.trans hr.2)
  exact h.unique (h.basisODE 1 0 k) (radial hg ha w) (left_mem_Icc.mpr h.order)
    (by simp [embed,hw.1]) (by simp [embed,hw.2]) hr

theorem real_density (hg : Speed g t) (ha : t < a) (hw : Reflecting w a)
    (hr : r ∈ Icc a b) :
    density (optical g) a b r k = w.u r^2/(b^2*w.energy b) := by
  have h := segment hg ha (hr.1.trans hr.2)
  have hb := right_mem_Icc.mpr h.order
  have hl := left_real hg ha hw hr
  have hlb := left_real hg ha hw hb
  have hrj := (h.rightODE k).real_current h rfl hr
  rw [← (h.rightODE k).real_current h rfl hb,h.end_current] at hrj
  have hlj := (h.basisODE 1 0 k).real_current h rfl hr
  have hz : J (L (optical g) a k) r = 0 := by simpa [L,J] using hlj
  have hd : ‖(R (optical g) a b k).p a‖^2 = b^2 * (b^2*w.energy b) := by
    rw [← h.wr k hb,W,hlb.1,hlb.2,(h.terminal _).1,(h.terminal _).2]
    simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,
      Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
      ← Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,Complex.one_re,Complex.one_im,
      Wave.energy]
    ring
  rw [density,h.real_Z k hr,hd,hz,hrj,hl.1,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    mul_zero,sub_zero,mul_comm _ (b^2)]
  exact mul_div_mul_left _ _ (pow_pos (h.left.trans_le h.order) 2).ne'

lemma free_limit (hg : Speed g t) (ha : t < a) (hk : 0 < k)
    (hw : Reflecting w a) (ho : Outgoing P) :
    Tendsto w.freeEnergy atTop (𝓝 ((P.N a)⁻¹/k^2)) := by
  apply ((ho.reflecting_energy hw hg.start ha).div_const (k^2)).congr
  intro r
  exact mul_div_cancel_left₀ _ (pow_pos hk 2).ne'

lemma shear (hg : Speed g t) (hk : 0 < k) {L : ℝ}
    (htop : Tendsto w.freeEnergy atTop (𝓝 L)) :
    Tendsto (fun b => b^2 * w.energy b) atTop (𝓝 L) := by
  have hδ : Tendsto (fun b => |g b*w.u b/k|) atTop (𝓝 0) := by
    have hu := (htop.sqrt.div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop)).div_const k
    rw [zero_div] at hu
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hu
    filter_upwards [eventually_gt_atTop t] with b hb
    have hb' := hg.radius_pos hb
    rw [id_eq,abs_div,abs_of_pos hk,abs_mul,abs_of_pos (hg.pos hb)]
    apply div_le_div_of_nonneg_right _ hk.le
    refine (mul_le_of_le_one_left (abs_nonneg _) (hg.le hb)).trans ?_
    rw [le_div_iff₀ hb']
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow,sq_abs,mul_comm]
    unfold Wave.freeEnergy Wave.Y
    rw [mul_pow]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hZ : Tendsto (fun b => w.Z b*(g b*w.u b/k)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    have he := htop.sqrt.mul hδ
    rw [mul_zero] at he
    refine squeeze_zero (fun _ => abs_nonneg _) (fun b => ?_) he
    simp only [Function.comp_apply,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have he := (htop.sub (hZ.const_mul 2)).add (hδ.pow 2)
  norm_num only [mul_zero,sub_zero,zero_pow,add_zero] at he
  refine he.congr fun b => ?_
  simp only [sq_abs,Wave.freeEnergy,Wave.Y,Wave.Z,Wave.energy]
  ring

theorem density_limit (hg : Speed g t) (ha : t < a) (hk : 0 < k)
    (hw : Reflecting w a) (ho : Outgoing P) (hr : a ≤ r) :
    Tendsto (fun b => density (optical g) a b r k) atTop (𝓝 (k^2*P.N a*w.u r^2)) := by
  have hn := ho.N_pos hg.start hk ha
  have he := (tendsto_const_nhds (x := w.u r^2)).div
    (shear hg hk (free_limit hg ha hk hw ho)) (by positivity)
  rw [show w.u r^2/((P.N a)⁻¹/k^2) = k^2*P.N a*w.u r^2 by field_simp] at he
  refine he.congr' ?_
  filter_upwards [eventually_ge_atTop r] with b hb
  exact (real_density hg ha hw ⟨hr,hb⟩).symm

/-- No large-frequency concentration as the lead moves. A single
positive lower frequency cutoff suffices, with no upper cutoff. -/
theorem density_bound (hg : Speed g t) (ha : t < a) {ε : ℝ} (hε : 0 < ε)
    (hk : ε ≤ k) (hw : Reflecting w a) (ho : Outgoing P) (hb : a ≤ b) :
    density (optical g) a b a k ≤
      Real.exp (2*(3/a/ε)) * (2+2/(a*ε)^2) / a^2 := by
  have hp := hε.trans_le hk
  have h₀ := hg.radius_pos ha
  have h₁ := h₀.trans_le hb
  have hn := ho.N_pos hg.start hp ha
  have hL : 0 < (P.N a)⁻¹/k^2 := by positivity
  have hl := free_limit hg ha hp hw ho
  have hfb := w.positive_of_limit hg hL hl (ha.trans_le hb)
  have hfa := w.positive_of_limit hg hL hl ha
  have hlog {c : ℝ} (hc : a ≤ c) :
      |log ((P.N a)⁻¹/k^2) - log (w.freeEnergy c)| ≤ 3/a/ε := by
    refine (w.free_log_bound hg hp hL hl (ha.trans_le hc)).trans ?_
    refine (div_le_div_of_nonneg_right (hg.tail_bound (ha.trans_le hc)) hp.le).trans ?_
    gcongr
  have hf : a^2 ≤ Real.exp (2*(3/a/ε)) * w.freeEnergy b := by
    have hu : a^2 ≤ w.freeEnergy a := by
      simpa only [Wave.freeEnergy,Wave.Y,hw.1,mul_one] using
        (le_add_of_nonneg_right (a := w.Y a^2) (sq_nonneg (w.Z a)))
    refine hu.trans ?_
    rw [← Real.log_le_log_iff hfa (mul_pos (Real.exp_pos _) hfb), Real.log_mul
      (Real.exp_pos _).ne' hfb.ne',Real.log_exp]
    linarith [(abs_le.mp (hlog le_rfl)).1,(abs_le.mp (hlog hb)).2]
  have hu : (g b*w.u b/k)^2 ≤ (b*w.u b)^2/(a*ε)^2 := by
    rw [← div_pow]
    have hga := hg.pos (ha.trans_le hb)
    have hq : 0 ≤ g b/k := by positivity
    have hq' : g b/k ≤ b/(a*ε) := by
      rw [div_le_div_iff₀ hp (by positivity)]
      exact (mul_le_of_le_one_left (by positivity) (hg.le (ha.trans_le hb))).trans
        (by gcongr)
    rw [show g b*w.u b/k = g b/k*w.u b by ring,
      show b*w.u b/(a*ε) = b/(a*ε)*w.u b by ring,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq hq' _) (sq_nonneg _)
  have hq : w.freeEnergy b ≤ (2+2/(a*ε)^2)*(b^2*w.energy b) := by
    have ht : 0 ≤ (b*w.v b)^2/(a*ε)^2 := by positivity
    unfold Wave.freeEnergy Wave.Y Wave.Z Wave.energy
    have hh := sq_nonneg (g b*w.u b/k-b*w.v b)
    simp only [div_eq_mul_inv] at hu ht hh ⊢
    linarith only [hu,ht,sq_nonneg (b*w.u b),hh]
  have he := hf.trans (mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le)
  have hpos : 0 < b^2*w.energy b := pos_of_mul_pos_right (hfb.trans_le hq) (by positivity)
  rw [real_density hg ha hw (left_mem_Icc.mpr hb),hw.1,one_pow,
    div_le_div_iff₀ hpos (by positivity),one_mul,mul_assoc]
  exact he

end HawkingRadiation.Uniform.Weyl
