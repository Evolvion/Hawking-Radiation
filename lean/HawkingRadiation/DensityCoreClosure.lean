import HawkingRadiation.DensityCoreRigidity
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Closing the optical comparison without an assumed radius limit

Only on a putative violating subsequence do we need to recover the
optical profile. The signed support bound and the wave comparison
already give the needed leading ceiling on that subsequence.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

open Support

variable {e : ℕ → Exterior} {t u v I J : ℕ → ℝ} {r R p q : ℕ → ℝ → ℝ}
  {P : ℝ → ℝ} {ρ B C : ℝ} {F : Exterior → ℝ}

theorem scaled_log (hl : CoreLimit e t) :
    Tendsto (fun n => t n*scaleLog (t n)) atTop (𝓝 0) := by
  have ht := tendsto_nhdsWithin_iff.mpr ⟨hl.cold,Eventually.of_forall
    (fun n => show t n ∈ Ioi (0:ℝ) from scale_pos hl.scale n)⟩
  have hh := (tendsto_log_mul_rpow_nhdsGT_zero (show (0:ℝ) < 1 by norm_num)).comp ht
  have hg := hl.cold.sub hh
  rw [sub_zero] at hg
  apply hg.congr'
  filter_upwards with n
  simp only [Function.comp_apply,Real.rpow_one,scaleLog,one_div,log_inv]
  ring

theorem Window.reference_limit {s₀ : ℕ → ℝ} {h g : ℕ → ℝ → ℝ}
    (w : Window e t I J s₀ h g ρ C) (hl : CoreLimit e t) :
    Tendsto (fun n => J n/t n) atTop (𝓝 target) := by
  have ha := alpha_reference.comp (cold_scale hl.cold hl.scale)
  let d (n : ℕ) := (J n - leading (reference (e n).τ) (t n))/t n
  have hh : Tendsto d atTop (𝓝 0) := by
    have hu := (scaled_log hl).const_mul C
    rw [mul_zero] at hu
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _)
    filter_upwards [w.first] with n hn
    have ht := scale_pos hl.scale n
    change |(_ : ℝ)/t n| ≤ _
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
    linarith only [hn]
  have hw := hh.add ((tendsto_const_nhds (x := 12*π-2*seriesMoment)).div ha AStar_pos.ne')
  rw [zero_add] at hw
  apply hw.congr'
  filter_upwards with n
  have ht := scale_pos hl.scale n
  have ha' := alpha_pos (reference (e n).τ)
  simp only [Function.comp_apply,d,leading,Pi.div_apply]
  field_simp
  ring

private theorem ceiling (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hp : Outer t u p P ρ B) (hJ : Tendsto (fun n => J n/t n) atTop (𝓝 target))
    (hw : WaveDifference e t F ρ
      (fun n => full ρ (t n) (p n) (e n) (u n) (r n)) J)
    (hf : ∀ n, F (e n) - F (reference (e n).τ) ≤ t n * remainder (e n) ρ) :
    Lower (fun n => -scaled (e n) (t n) (u n) (r n)) (-target) := by
  have ha := alpha_reference.comp (cold_scale hl.cold hl.scale)
  have he := ((tendsto_const_nhds (x := 12*π-2*seriesMoment)).div ha AStar_pos.ne').sub
    ((tendsto_const_nhds (x := 12*π-2*seriesMoment)).div hl.fixed AStar_pos.ne')
  rw [sub_self] at he
  have hrad := (hp.radial_limit hl).mul hl.cold
  rw [mul_zero] at hrad
  have hcomp := ((hJ.neg.add he).add hrad).sub (hl.cold.const_mul 2)
  rw [add_zero,add_zero,mul_zero,sub_zero] at hcomp
  apply (Lower.of_tendsto hcomp).mono
  filter_upwards [hw (-1) (by norm_num),hl.support hρ (-1) (by norm_num)] with n hn hs
  have ht := scale_pos hl.scale n
  have hb := hf n
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [lt_div_iff₀ ht] at hs
  have hz : remainder (e n) ρ ≤ penalty * (excessPos (e n) ρ + (alpha (e n)-AStar)^2/8) := by
    unfold remainder
    exact mul_le_mul_of_nonneg_left (by linarith only [(show 0 ≤ excessPos (e n) ρ from le_max_right _ _)]) penalty_pos.le
  have hg := mul_lt_mul_of_pos_left (lt_of_lt_of_le hs
    (sub_le_sub_left hz (atCut (e n) ρ - atCut (reference (e n).τ) ρ))) ht
  unfold atCut cost at hg
  unfold full at hn
  simp only [Function.comp_apply,Pi.div_apply,scaled]
  rw [show radial ρ (t n) (p n) / (t n)^2 * t n = radial ρ (t n) (p n)/t n by field_simp]
  apply le_of_mul_le_mul_left _ ht
  simp only [mul_add,mul_sub,mul_neg,mul_div_cancel₀ _ ht.ne']
  linarith only [hn,hg,hb]

private theorem initial_limit (hl : CoreLimit e t)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n))
    (hu : Tendsto u atTop (𝓝 0)) (hm : Matching e (fun n => reference (e n).τ) t u v) :
    Tendsto (fun n => y (e n) (101/100)) atTop (𝓝 0) := by
  have ht := cold_scale hl.cold hl.scale
  have ha := alpha_reference.comp ht
  have hx := (hu.add hl.cold).add ((hl.cold.const_mul 100).div ha AStar_pos.ne')
  rw [mul_zero,zero_div,zero_add,zero_add] at hx
  apply tendsto_const_nhds.squeeze' hx (Eventually.of_forall fun _ =>
    (y_pos _ (show (1:ℝ) < 101/100 by norm_num)).le)
  unfold Matching at hm
  filter_upwards [h,g,ht.eventually rn_reference,hm.eventually_lt_const zero_lt_one]
    with n hn gn hfn hmn
  have h₀ := hn.start.1
  have h₁ := gn.start.1
  have hh := log_nonpos (show 0 ≤ max (u n) (v n) by positivity) (max_le hn.start.2 gn.start.2)
  have he : startError (e n) (reference (e n).τ) (t n) (u n) (v n) ≤ 1 :=
    (le_mul_of_one_le_right (le_max_right _ _) (by linarith only [hh] :
      1 ≤ 1-log (max (u n) (v n)))).trans hmn.le
  have hw := (div_le_iff₀ hn.pos).mp ((le_max_left _ _).trans he)
  simp only [Function.comp_apply,Pi.div_apply]
  linarith only [hw,h₁,(hfn.start gn.scale).2]

theorem Outer.subseq {φ : ℕ → ℕ} (h : Outer t u p P ρ B) (hφ : Tendsto φ atTop atTop) :
    Outer (t ∘ φ) (u ∘ φ) (p ∘ φ) P ρ B :=
  ⟨hφ.eventually h.start,hφ.eventually h.cont,hφ.eventually h.bound,
    fun x hx => (h.limit x hx).comp hφ⟩

theorem sharp_radius (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n))
    (hb : 1 ≤ B) (hp : Outer t u p P ρ B) (hq : Outer t v q P ρ B)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0))
    (hm : Matching e (fun n => reference (e n).τ) t u v)
    (hw : WaveDifference e t F ρ
      (fun n => full ρ (t n) (p n) (e n) (u n) (r n))
      (fun n => full ρ (t n) (q n) (reference (e n).τ) (v n) (R n)))
    (hf : ∀ n, F (e n) - F (reference (e n).τ) ≤ t n * remainder (e n) ρ) :
    ∀ s > 0, Tendsto (fun n => (r n s-1)/t n) atTop (𝓝 (Z s)) := by
  obtain ⟨_,w⟩ := core_window hl hρ h g hb hp hq hr
  have hu : Tendsto u atTop (𝓝 0) := by
    have hg := hl.cold.const_mul B
    rw [mul_zero] at hg
    exact hl.cold.squeeze' hg ((hp.range hl hρ).mono fun _ hn => hn.1)
      ((hp.range hl hρ).mono fun _ hn => hn.2)
  have hs : Sharp e t u r := ⟨hl,h,hu,initial_limit hl h g hu hm,
    ceiling hl hρ hp (w.reference_limit hl) hw hf⟩
  exact fun _ hx => hs.radius hx

/-- The full quadratic comparison, with its positive remainder, only
uses the wave inequality and geometric fixed-interval and start data.
There is no convergence assumption after the optical switch. -/
theorem comparison (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (h : ∀ᶠ n in atTop, Core (e n) (t n) (u n) (r n))
    (g : ∀ᶠ n in atTop, Core (reference (e n).τ) (t n) (v n) (R n))
    (hb : 1 ≤ B) (hp : Outer t u p P ρ B) (hq : Outer t v q P ρ B)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0))
    (hm : Matching e (fun n => reference (e n).τ) t u v)
    (hw : WaveDifference e t F ρ
      (fun n => full ρ (t n) (p n) (e n) (u n) (r n))
      (fun n => full ρ (t n) (q n) (reference (e n).τ) (v n) (R n))) :
    Lower (fun n => (F (e n)-F (reference (e n).τ)-t n*remainder (e n) ρ)/(t n)^2) 0 := by
  intro b hb'
  by_contra hbad
  obtain ⟨φ,hφ,hfail⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  have hf (n : ℕ) : F (e (φ n))-F (reference (e (φ n)).τ) ≤
      t (φ n)*remainder (e (φ n)) ρ := by
    have hn := not_lt.mp (hfail n)
    have ht := scale_pos hl.scale (φ n)
    rw [div_le_iff₀ (by positivity)] at hn
    linarith only [hn,mul_neg_of_neg_of_pos hb' (sq_pos_of_pos ht)]
  have he := hl.subseq hφ
  have h₁ := hφ.eventually h
  have h₂ := hφ.eventually g
  have h₃ := hp.subseq hφ
  have h₄ := hq.subseq hφ
  have h₅ := hr.comp hφ
  unfold Matching at hm
  have h₆ := hm.comp hφ
  have h₇ : WaveDifference (e ∘ φ) (t ∘ φ) F ρ
      (fun n => full ρ (t (φ n)) (p (φ n)) (e (φ n)) (u (φ n)) (r (φ n)))
      (fun n => full ρ (t (φ n)) (q (φ n)) (reference (e (φ n)).τ) (v (φ n)) (R (φ n))) :=
    fun z hz => hφ.eventually (hw z hz)
  have hz := sharp_radius he hρ h₁ h₂ hb h₃ h₄ h₅ h₆ h₇ hf
  have hi := inner_comparison he hρ h₁ h₂ hb h₃ h₄ h₅ h₆
    (fun s hs => hz s (zero_lt_one.trans_le hs))
  obtain ⟨n,hn⟩ := (he.comparison hρ h₇ hi b hb').exists
  exact hfail n hn

end HawkingRadiation.Density
