import HawkingRadiation.TransitionModes

/-! # Continuity in frequency without fixing the free phases -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

open Real

/-- At one end of the interval the determinant is uniformly small.
On compact radial intervals the frequency difference controls its change. -/
theorem det_zero (P : (u : ℝ) → Solution g u (Ioi t)) (hg : Speed g t)
    (ht : 0 < t) (hk : 0 < k) (hr : t < r)
    (he : ∀ ε : ℝ, 0 < ε → ∃ a : ℝ, t < a ∧ ∃ B : ℝ, 0 ≤ B ∧
       ∀ u, k/2 ≤ u → (∀ x ∈ uIcc a r, BoundedAt (P u) x B) ∧ ‖det (P u) (P k) a‖ < ε) :
    Tendsto (fun u => det (P u) (P k) r) (𝓝 k) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hp
  obtain ⟨a,ha,B,hb,hu⟩ := he (ε/2) (half_pos hp)
  obtain ⟨C,hC⟩ := det_change hg ht ha hr hb
  have hc : Tendsto (fun u => |u-k| * C) (𝓝 k) (𝓝 0) := by
    simpa only [sub_self,abs_zero,zero_mul] using!
      ((tendsto_id (x := 𝓝 k)).sub_const k).abs.mul_const C
  filter_upwards [hc.eventually_lt_const (half_pos hp),lt_mem_nhds (half_lt_self hk)] with u huc h
  obtain ⟨hu₁,hu₂⟩ := hu u (le_of_lt h)
  have he' := hC (P u) (P k) hu₁ (hu _ (half_lt_self hk).le).1
  rw [dist_zero_right]
  linarith only [norm_sub_norm_le (det (P u) (P k) r) (det (P u) (P k) a),he',hu₂,huc]

namespace Modes
variable (M : Modes g t)

theorem inner_det_limit (hk : 0 < k) (hr : t < r) :
    Tendsto (fun u => det (M.inner u) (M.inner k) r) (𝓝 k) (𝓝 0) := by
  refine det_zero M.inner M.speed M.start hk hr ?_
  intro ε he
  have ha : Tendsto (fun x : ℝ => x) (𝓝[>] t) (𝓝 t) := nhdsWithin_le_nhds
  have hd := (((ha.pow 2).sub_const (t^2)).sqrt.mul ha).const_mul 2
  rw [sub_self,sqrt_zero,zero_mul,mul_zero] at hd
  obtain ⟨a,h₁,h₂⟩ := ((hd.eventually_lt_const he).and
    (show ∀ᶠ x in 𝓝[>] t, x ∈ Ioo t r from Ioo_mem_nhdsGT hr)).exists
  have ht := M.start
  have hp := ht.trans h₂.1
  refine ⟨a,h₂.1,r,(ht.trans hr).le,?_⟩
  intro u hu
  have hx := (half_pos hk).trans_le hu
  constructor
  · intro x hs
    rw [uIcc_of_le h₂.2.le] at hs
    obtain ⟨_,hl,hm⟩ := inner_size (M.inc hx) ht (h₂.1.trans_le hs.1)
    exact ⟨hl.trans hs.2,hm.trans hs.2⟩
  have hright {l : ℝ} (hl : 0 < l) :
      ‖rightWave (M.inner l) a‖ ≤ √(a^2-t^2) := by
    apply Real.le_sqrt_of_sq_le
    have hu' := (inner_size (M.inc hl) ht h₂.1).2.1
    nlinarith [inner_flux (M.inc hl) ht h₂.1,norm_nonneg (leftWave (M.inner l) a)]
  unfold det
  refine lt_of_le_of_lt (norm_sub_le ..) ?_
  rw [norm_mul,norm_mul]
  have h {l v : ℝ} (hl : 0 < l) (hv : 0 < v) :=
    mul_le_mul (hright hl) (inner_size (M.inc hv) ht h₂.1).2.1 (norm_nonneg _) (sqrt_nonneg _)
  linarith only [h hx hk,h hk hx,h₁]

theorem outer_unif (hk : 0 < k) {u : ℝ} (hu : k/2 ≤ u) (hr : t < r) :
    BoundedAt (M.outer u) r (101+100/(k*t)) := by
  have ht := M.start
  have hp := (half_pos hk).trans_le hu
  have ha := ht.trans hr
  have hf := outer_flux (M.out hp) ht hr
  have hb : ‖leftWave (M.outer u) r‖ ≤ 100 + 100/(k*t) := by
    rcases le_total (u*r) 1 with hm | hm
    · have he := reflected_small M.speed (M.out hp) hp hr hm
      have hh := (le_div_iff₀ hp).mp he
      apply le_trans _ (le_add_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100))
      rw [le_div_iff₀ (mul_pos hk ht)]
      have hc := mul_le_mul hu hr.le ht.le hp.le
      linarith only [hh,mul_le_mul_of_nonneg_left hc (norm_nonneg (leftWave (M.outer u) r))]
    have he := reflected_large M.speed (M.out hp) hp hr hm
    linarith [mul_le_mul_of_nonneg_left (one_le_sqrt.mpr hm) (norm_nonneg (leftWave (M.outer u) r)),
      show 0 < 100/(k*t) by positivity]
  have hc : ‖rightWave (M.outer u) r‖ ≤ 1 + ‖leftWave (M.outer u) r‖ := by
    nlinarith [norm_nonneg (leftWave (M.outer u) r)]
  exact ⟨by linarith,by linarith⟩


theorem outer_det_limit (hk : 0 < k) (hr : t < r) :
    Tendsto (fun u => det (M.outer u) (M.outer k) r) (𝓝 k) (𝓝 0) := by
  refine det_zero M.outer M.speed M.start hk hr ?_
  intro ε he
  have ht := M.start
  let B := 101 + 100/(k*t)
  have hb : 0 < B := by unfold B; positivity
  have hu : Tendsto (fun x : ℝ => k/2*x) atTop atTop :=
    tendsto_id.atTop_mul_const' (half_pos hk) |>.congr (by intro x; simp [mul_comm])
  have hd := tendsto_const_nhds (x := (100:ℝ)*B) |>.div_atTop (tendsto_sqrt_atTop.comp hu)
  obtain ⟨a,h₁,h₂,h₃⟩ := ((hd.eventually_lt_const he).and
    ((eventually_gt_atTop t).and (hu.eventually_ge_atTop 1))).exists
  have hp := ht.trans h₂
  have h₄ : 1 ≤ k/2*a := h₃
  have h₅ {l : ℝ} (hl : k/2 ≤ l) : ‖leftWave (M.outer l) a‖ ≤ 50 / √(k/2*a) := by
    have hh := (half_pos hk).trans_le hl
    have ha := mul_le_mul_of_nonneg_right hl hp.le
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt ha) (norm_nonneg _)).trans
      (reflected_large M.speed (M.out hh) hh h₂ (h₄.trans ha))
  refine ⟨a,h₂,B,hb.le,?_⟩
  intro u h
  refine ⟨fun _ hx => M.outer_unif hk h ((lt_min h₂ hr).trans_le hx.1),?_⟩
  unfold det
  refine lt_of_le_of_lt (norm_sub_le ..) ?_
  rw [norm_mul,norm_mul]
  have hk' := (half_lt_self hk).le
  have hm {l v : ℝ} (hl : k/2 ≤ l) (hv : k/2 ≤ v) :=
    mul_le_mul (M.outer_unif hk hl h₂).2 (h₅ hv) (norm_nonneg _) hb.le
  change 100*B/√(k/2*a) < ε at h₁
  refine (add_le_add (hm h hk') (hm hk' h)).trans_lt (lt_of_eq_of_lt ?_ h₁)
  unfold B
  ring

theorem q_cont (hk : 0 < k) (hr : t < r) : ContinuousAt (fun u => M.q u r) k := by
  have ht := M.start
  have hh := (M.inner_det_limit hk hr).norm.div_const (t^2)
  rw [norm_zero,zero_div] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [lt_mem_nhds hk] with u hu
  have hx := (inner_size (M.inc hu) ht hr).1
  have hy := (inner_size (M.inc hk) ht hr).1
  simp only [q,innerRatio,div_sub_div _ _ (norm_pos_iff.mp (ht.trans_le hx))
    (norm_pos_iff.mp (ht.trans_le hy)),norm_div,norm_mul,det,
    mul_comm (leftWave (M.inner u) r) (rightWave (M.inner k) r)]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos ht)
    ((sq t).le.trans (mul_le_mul hx hy ht.le (norm_nonneg _)))

theorem p_cont (hk : 0 < k) (hr : t < r) : ContinuousAt (fun u => M.p u r) k := by
  have ht := M.start
  have hh := (M.outer_det_limit hk hr).norm
  rw [norm_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [lt_mem_nhds hk] with u hu
  have hx := outer_size (M.out hu) ht hr
  have hy := outer_size (M.out hk) ht hr
  simp only [p,outerRatio,div_sub_div _ _ (norm_pos_iff.mp (zero_lt_one.trans_le hx))
    (norm_pos_iff.mp (zero_lt_one.trans_le hy)),norm_div,norm_mul,det]
  rw [mul_comm (leftWave (M.outer u) r),norm_sub_rev]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

theorem atCut_cont (N : Modes h t) (hk : 0 < k) (hr : t < r) :
    ContinuousAt (fun u => M.atCut N u r) k :=
  kernel_limit M.start hk (outer_lt (M.out hk) M.start hr) (inner_lt (N.inc hk) M.start hr)
    tendsto_id (M.p_cont hk hr) (N.q_cont hk hr)

end Modes
end HawkingRadiation.Response
