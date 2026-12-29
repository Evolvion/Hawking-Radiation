import HawkingRadiation.DensityCoreFixed

/-! # Obtaining the common radius before the full wave comparison

At a fixed cut one only needs a one-sided wave error smaller than t
to identify the profile. This separates the leading argument from the
quadratic wave calculation, which may then use that profile.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density
open Support

variable {e : ℕ → Exterior} {t u v J : ℕ → ℝ} {r p : ℕ → ℝ → ℝ}
  {P : ℝ → ℝ} {ρ B π₀ : ℝ} {F : Exterior → ℝ}

def leadingError (e : ℕ → Exterior) (t : ℕ → ℝ) (F : Exterior → ℝ) (ρ π₀ : ℝ) : Prop :=
  Lower (fun n => (F (e n)-F (refs e n) -
    t n*seriesMoment*((e n).Mg ρ-(refs e n).Mg ρ) -
    (inner ρ π₀ (t n) (e n) - inner ρ π₀ (t n) (refs e n)))/t n) 0

private theorem leading_ceiling (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (hp : Outer t u p P ρ B) (hJ : Tendsto (fun n => J n/t n) atTop (𝓝 target))
    (hw : Lower (fun n => (F (e n)-F (refs e n) -
      t n*seriesMoment*((e n).Mg ρ-(refs e n).Mg ρ) -
      (full ρ (t n) (p n) (e n) (u n) (r n) - J n))/t n) 0)
    (hf : ∀ n, F (e n) - F (refs e n) ≤ t n * remainder (e n) ρ) :
    Lower (fun n => -scaled (e n) (t n) (u n) (r n)) (-target) := by
  have ha := alpha_reference.comp (cold_scale hl.cold hl.scale)
  have he := ((tendsto_const_nhds (x := 12*π-2*seriesMoment)).div ha AStar_pos.ne').sub
    ((tendsto_const_nhds (x := 12*π-2*seriesMoment)).div hl.fixed AStar_pos.ne')
  rw [sub_self] at he
  have hrad := (hp.radial_limit hl).mul hl.cold
  rw [mul_zero] at hrad
  have hcomp := ((hJ.neg.add he).add hrad).sub hl.cold
  rw [add_zero,add_zero,sub_zero] at hcomp
  have hsum := hw.add (Lower.of_tendsto hcomp)
  rw [zero_add] at hsum
  apply hsum.mono
  filter_upwards [hl.support hρ (-1) (by norm_num)] with n hs
  have ht := scale_pos hl.scale n
  have hb := hf n
  rw [lt_div_iff₀ ht] at hs
  have hz : remainder (e n) ρ ≤ penalty * (excessPos (e n) ρ + (alpha (e n)-AStar)^2/8) := by
    unfold remainder
    exact mul_le_mul_of_nonneg_left (by linarith only [(show 0 ≤ excessPos (e n) ρ from le_max_right _ _)]) penalty_pos.le
  have hg := mul_lt_mul_of_pos_left (lt_of_lt_of_le hs
    (sub_le_sub_left hz (atCut (e n) ρ - atCut (reference (e n).τ) ρ))) ht
  unfold atCut cost at hg
  unfold refs at hb ⊢
  simp only [Function.comp_apply,Pi.div_apply,scaled,full]
  rw [show radial ρ (t n) (p n) / (t n)^2 * t n = radial ρ (t n) (p n)/t n by field_simp]
  apply le_of_mul_le_mul_left _ ht
  simp only [mul_add,mul_sub,mul_neg,mul_div_cancel₀ _ ht.ne']
  linarith only [hg,hb]

private theorem initial_small (hl : CoreLimit e t) (hρ : 60 ≤ ρ)
    (h : ∀ᶠ n in atTop, Floor ρ (floorValue/2) (e n)) :
    Tendsto (fun n => y (e n) (101/100)) atTop (𝓝 0) := by
  have hx : (101/100:ℝ) ∈ Icc (101/100) ρ := ⟨le_rfl,by linarith⟩
  let c := AStar/2*(floorValue/2)
  have hc : 0 < c := mul_pos (half_pos AStar_pos) (half_pos floorValue_pos)
  have ht := (hl.cold.const_mul 4).div_const c
  rw [mul_zero,zero_div] at ht
  apply tendsto_const_nhds.squeeze' ht (Eventually.of_forall fun _ =>
    (y_pos _ (show (1:ℝ) < 101/100 by norm_num)).le)
  filter_upwards [h,hl.fixed.eventually_const_lt (half_lt_self AStar_pos)] with n hn ha
  have hr : (1:ℝ) < 101/100 := by norm_num
  have hh : c ≤ (e n).Dcore (101/100) :=
    (mul_le_mul ha.le (hn _ hx) (half_pos floorValue_pos).le (alpha_pos _).le).trans
      (le_mul_of_one_le_left ((e n).potential_nonneg hr.le) (one_le_pow₀ hr.le))
  have hs := scale_pos hl.scale n
  have he := L_sq (e n) hr
  have hl' : L (e n) (101/100) ≤ 5 := by
    apply le_of_sq_le_sq _ (by norm_num)
    have hh' : (e n).Dcore (101/100) ≤ 4 := by
      have hh'' := ((e n).speed_bounds hr).2.1.trans ((e n).f_lt_one hr.le).le
      exact (mul_le_mul (show (101/100:ℝ)^2 ≤ 4 by norm_num)
        ((mul_le_of_le_one_left ((e n).g_nonneg hr.le) ((e n).lapse_le_one hr.le)).trans hh'')
        ((e n).potential_nonneg hr.le) (by norm_num)).trans (by norm_num)
    nlinarith [(e n).temperature.1,(e n).temperature.2]
  have hp := sub_pos.mpr (tau_lt_L (e n) hr)
  have hτ := (e n).temperature.1
  have hu : c/2 ≤ L (e n) (101/100) - (e n).τ := by
    linarith only [he,hh,hc,mul_le_mul_of_nonneg_right
      (show L (e n) (101/100)+(e n).τ ≤ 6 by linarith [(e n).temperature.2]) hp.le]
  have hhg := L_pos (e n) hr
  unfold y
  apply (div_le_div_of_nonneg_right (log_le_sub_one_of_pos (by positivity))
    (show 0 ≤ 4*π by positivity)).trans
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hu hτ.le, congrArg (fun z => z * (L (e n) (101/100) - (e n).τ)) (hl.scale n)]

/-- Pin down the whole leading optical profile using only a leading-order
wave comparison. In particular the profile is available in the proof
of the full, second-order wave comparison. -/
theorem Fixed.bootstrap (h : Fixed e t ρ) (hl : CoreLimit e t)
    (hρ : 60 ≤ ρ) (hπ : 0 ≤ π₀)
    (hr : Tendsto (fun n => |ratio (e n)-1| * scaleLog (t n)) atTop (𝓝 0))
    (hw : leadingError e t F ρ π₀)
    (hf : ∀ n, F (e n) - F (refs e n) ≤ t n * remainder (e n) ρ) :
    Sharp e t (startSeq ρ π₀ e t) (Density.paths ρ π₀ e t) := by
  obtain ⟨hc,hg⟩ := h.paths hl hρ hπ
  have hh := h.floors hl hρ
  have hu : Tendsto (startSeq ρ π₀ e t) atTop (𝓝 0) := by
    let B := |π₀|+ρ/(floorValue/2)
    have hB := hl.cold.mul_const B
    rw [zero_mul] at hB
    apply hl.cold.squeeze' hB (Eventually.of_forall fun n => start_ge _ (scale_pos hl.scale n) hρ hπ)
    filter_upwards [hh] with n hn
    have hx : (101/100:ℝ) ∈ Icc (101/100) ρ := ⟨le_rfl,by linarith⟩
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (harmonic_bound π₀ (half_pos floorValue_pos) hn.1 hx)) (scale_pos hl.scale n).le
  refine ⟨hl,hc,hu,initial_small hl hρ (hh.mono fun _ hn => hn.1),?_⟩
  intro x hx
  by_contra hb
  obtain ⟨φ,P,B,hφ,hbad,hB,hp,hq⟩ := h.outer hl hρ hπ (not_eventually.mp hb)
  have he := hl.subseq hφ
  obtain ⟨_,w⟩ := core_window (r := Density.paths ρ π₀ e t ∘ φ)
    (R := Density.paths ρ π₀ (refs e) t ∘ φ) he hρ
    (hφ.eventually hc) (hφ.eventually hg) hB hp hq (hr.comp hφ)
  have hd : leadingError (e ∘ φ) (t ∘ φ) F ρ π₀ := fun z hz => hφ.eventually (hw z hz)
  have hz := leading_ceiling (F := F) (r := Density.paths ρ π₀ e t ∘ φ) he hρ hp
    (w.reference_limit he) hd (fun n => hf (φ n))
  obtain ⟨n,hn⟩ := (hz x hx).exists
  exact hbad n hn

open Transfer Throat

/-- Uniform convergence of the rescaled radius, including the end at infinity. -/
theorem Sharp.uniform_radius (h : Sharp e t u r) {a : ℝ} (ha : 0 < a) :
    TendstoUniformlyOn (fun n s => (r n s-1)/t n) Z atTop (Ici a) := by
  let c := 2*(bandWeight/18*weight a)
  have hc : 0 < c := by
    have := bandWeight_pos
    unfold c weight
    exact mul_pos (by norm_num) (mul_pos (by positivity) (lt_min zero_lt_one (by positivity)))
  have ht := h.l1.div_const c
  rw [zero_div] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [h.profile,h.start.eventually_lt_const ha,ht.eventually_lt_const hε] with n hn hu hb
  intro s has
  have hs := ha.trans_le has
  let G := paid (e n) (t n) (u n) (r n)
  let H := speed (e n) (t n) (r n)
  obtain ⟨hi,he⟩ := hn.exact_mass (hu.le.trans has)
  obtain ⟨hj,hj'⟩ := ideal_mass hs
  have hw : IntegrableOn (fun x => |G x - ideal x|) (Ioi 0) :=
    (hn.paid_integrable.sub ideal_integrable).abs
  have hh : (∫ x in Ioi s, c * |H x/t n - W x/AStar|) ≤
      ∫ x in Ioi s, |G x - ideal x| := by
    apply setIntegral_mono_on ((((hi.div_const (t n)).sub hj).abs).const_mul c)
      (hw.mono_set (Ioi_subset_Ioi hs.le)) measurableSet_Ioi
    intro x hx
    have hax : a < x := lt_of_le_of_lt has hx
    have hx' : u n < x := hu.trans hax
    have hm : c ≤ 2*phaseMean x := mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left (weight_mono ha.le hax.le)
        (div_nonneg bandWeight_pos.le (by norm_num))).trans (phase_lower (hs.trans hx).le))
      (by norm_num)
    simp only [Pi.sub_apply,G,ideal,paid]
    rw [indicator_of_mem (show x ∈ Ioi (u n) from hx'),← mul_sub,abs_mul,
      abs_of_pos (hc.trans_le hm)]
    exact mul_le_mul_of_nonneg_right hm (abs_nonneg _)
  have hh' : (∫ x in Ioi s, |G x - ideal x|) ≤ ∫ x in Ioi 0, |G x - ideal x| :=
    setIntegral_mono_set hw (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ hx => Ioi_subset_Ioi hs.le hx)
  rw [integral_const_mul] at hh
  have hq : (∫ x in Ioi s, H x/t n - W x/AStar) = (r n s-1)/t n - Z s := by
    unfold H
    rw [integral_sub (hi.div_const (t n)) hj,integral_div,← tail,he,hj']
  apply lt_of_le_of_lt _ hb
  rw [dist_comm,Real.dist_eq,← hq,le_div_iff₀ hc,mul_comm (|_|)]
  exact (mul_le_mul_of_nonneg_left abs_integral_le_integral_abs hc.le).trans (hh.trans hh')

end HawkingRadiation.Density
