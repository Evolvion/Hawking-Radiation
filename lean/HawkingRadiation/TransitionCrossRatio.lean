import HawkingRadiation.TransitionCrossDet

/-! # Jointly continuous speeds give continuous wave ratios

Flux controls the determinant at a radius close to the horizon for the
incoming waves and at a large radius for the outgoing waves.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {e : ℝ → Exterior} {s : Set ℝ} {τ k r : ℝ}

namespace Cross

def frame (u : Exterior) := frames u (horizonScale_pos u)

theorem scale_le_one (u : Exterior) : horizonScale u ≤ 1 := by
  rw [horizonScale, div_le_iff₀ (by positivity)]
  linarith only [u.temperature.2, pi_gt_three]

theorem half_scale (he : ContinuousFamily e s) (ht : τ ∈ s) :
    ∀ᶠ u in 𝓝[s] τ, horizonScale (e τ)/2 ≤ horizonScale (e u) :=
  (he.scale τ ht).tendsto.eventually_const_le (half_lt_self (horizonScale_pos (e τ)))

theorem inner_uniform (u : Exterior) (hk : 0 < k) (hr : 1 < r) :
    bounded ((frame u).inner k) r r ∧
    ‖right ((frame u).inner k) r‖ ≤ √(r^2-1) := by
  have hp := horizonScale_pos u
  have hh := lt_mul_of_one_lt_right hp hr
  have hi := (frame u).inc hk
  obtain ⟨_,hl,hm⟩ := inner_size hi hp hh
  have hx : horizonScale u * r ≤ r :=
    mul_le_of_le_one_left (zero_lt_one.trans hr).le (scale_le_one u)
  refine ⟨⟨hl.trans hx,hm.trans hx⟩,Real.le_sqrt_of_sq_le ?_⟩
  have hf := inner_flux hi hp hh
  have hs := pow_le_pow_left₀ (norm_nonneg _) hl 2
  have h₁ : (horizonScale u)^2 ≤ 1 := pow_le_one₀ hp.le (scale_le_one u)
  have h₂ : 0 ≤ r^2 - 1 := by nlinarith
  unfold right
  nlinarith only [hf,hs,mul_le_of_le_one_left h₂ h₁]

theorem inner_zero (he : ContinuousFamily e s) (ht : τ ∈ s) (hk : 0 < k) (hr : 1 < r) :
    Tendsto (fun u => cross ((frame (e u)).inner k) ((frame (e τ)).inner k) r)
      (𝓝[s] τ) (𝓝 0) := by
  refine cross_zero he (fun u => (frame (e u)).inner k) ht hk hr ?_
  intro ε hε
  have ha : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hd := (((ha.pow 2).sub_const 1).sqrt.mul_const r).const_mul 2
  rw [one_pow,sub_self,sqrt_zero,zero_mul,mul_zero] at hd
  obtain ⟨a,h₁,h₂⟩ := ((hd.eventually_lt_const hε).and
    (show ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Ioo 1 r from Ioo_mem_nhdsGT hr)).exists
  refine ⟨a,h₂.1,r,(zero_lt_one.trans hr).le,?_⟩
  filter_upwards with u
  constructor
  · intro x hx
    rw [uIcc_of_le h₂.2.le] at hx
    obtain ⟨hl,hm⟩ := (inner_uniform (e u) hk (h₂.1.trans_le hx.1)).1
    exact ⟨hl.trans hx.2,hm.trans hx.2⟩
  have hh (l v : Exterior) :=
    mul_le_mul (inner_uniform l hk h₂.1).2
      ((inner_uniform v hk h₂.1).1.1.trans h₂.2.le) (norm_nonneg _) (sqrt_nonneg _)
  unfold cross
  refine lt_of_le_of_lt (norm_sub_le ..) ?_
  rw [norm_mul,norm_mul]
  linarith only [hh (e u) (e τ),hh (e τ) (e u),h₁]

theorem outer_uniform {u v : Exterior} (h : horizonScale v/2 ≤ horizonScale u)
    (hk : 0 < k) (hr : 1 < r) :
    bounded ((frame u).outer k) r (101 + 100/(k*(horizonScale v/2))) := by
  have ht' := half_pos (horizonScale_pos v)
  have ha := mul_le_mul_of_nonneg_left h hk.le
  have hb := add_le_add_right
    (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 100) (mul_pos hk ht') ha) 101
  obtain ⟨hl,hm⟩ := (frame u).outer_unif hk (half_lt_self hk).le
    (lt_mul_of_one_lt_right (horizonScale_pos u) hr)
  exact ⟨hl.trans hb, hm.trans hb⟩

theorem outer_zero (he : ContinuousFamily e s) (ht : τ ∈ s) (hk : 0 < k) (hr : 1 < r) :
    Tendsto (fun u => cross ((frame (e u)).outer k) ((frame (e τ)).outer k) r)
      (𝓝[s] τ) (𝓝 0) := by
  refine cross_zero he (fun u => (frame (e u)).outer k) ht hk hr ?_
  intro ε hε
  let L := horizonScale (e τ)/2
  let B := 101 + 100/(k*L)
  have hl : 0 < L := half_pos (horizonScale_pos (e τ))
  have hb : 0 < B := by unfold B; positivity
  have hu : Tendsto (fun x : ℝ => k*L*x) atTop atTop :=
    tendsto_id.atTop_mul_const' (mul_pos hk hl) |>.congr (by intro x; simp [mul_comm])
  have hd := tendsto_const_nhds (x := (100:ℝ)*B) |>.div_atTop (tendsto_sqrt_atTop.comp hu)
  obtain ⟨a,h₁,h₂,h₃⟩ := ((hd.eventually_lt_const hε).and
    ((eventually_gt_atTop 1).and (hu.eventually_ge_atTop 1))).exists
  have hp := zero_lt_one.trans h₂
  have hleft {u : Exterior} (ha : horizonScale (e τ)/2 ≤ horizonScale u) :
      ‖left ((frame u).outer k) a‖ ≤ 50 / √(k*L*a) := by
    have hm : k*L*a ≤ k*(horizonScale u*a) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha hp.le) hk.le
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hm) (norm_nonneg _)).trans
      (reflected_large (frame u).speed ((frame u).out hk) hk
        (lt_mul_of_one_lt_right (horizonScale_pos u) h₂) (h₃.trans hm))
  refine ⟨a,h₂,B,hb.le,?_⟩
  filter_upwards [half_scale he ht] with u ha
  refine ⟨fun _ hx => outer_uniform ha hk ((lt_min h₂ hr).trans_le hx.1),?_⟩
  unfold cross
  refine lt_of_le_of_lt (norm_sub_le ..) ?_
  rw [norm_mul,norm_mul]
  have hτ := (half_lt_self (horizonScale_pos (e τ))).le
  have hm {l v : Exterior} (hl : horizonScale (e τ)/2 ≤ horizonScale l)
      (hv : horizonScale (e τ)/2 ≤ horizonScale v) :=
    mul_le_mul (outer_uniform hl hk h₂).2 (hleft hv) (norm_nonneg _) hb.le
  change 100*B/√(k*L*a) < ε at h₁
  refine (add_le_add (hm ha hτ) (hm hτ ha)).trans_lt (lt_of_eq_of_lt ?_ h₁)
  unfold B L
  ring

end Cross

namespace ContinuousFamily

open Cross

/-- Continuity of the incoming reflection ratio at fixed frequency and radius. -/
theorem q_cont (he : ContinuousFamily e s) (ht : τ ∈ s) (hk : 0 < k) (hr : 1 < r) :
    ContinuousWithinAt (fun u => (frame (e u)).q k (horizonScale (e u) * r)) s τ := by
  have hp := horizonScale_pos (e τ)
  have hh := (Cross.inner_zero he ht hk hr).norm.div_const
    (horizonScale (e τ)/2 * horizonScale (e τ))
  rw [norm_zero,zero_div] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards [Cross.half_scale he ht] with u ha
  have hp' := horizonScale_pos (e u)
  have hx := (inner_size ((frame (e u)).inc hk) hp' (lt_mul_of_one_lt_right hp' hr)).1
  have hy := (inner_size ((frame (e τ)).inc hk) hp (lt_mul_of_one_lt_right hp hr)).1
  simp only [Modes.q,innerRatio,div_sub_div _ _ (norm_pos_iff.mp (hp'.trans_le hx))
    (norm_pos_iff.mp (hp.trans_le hy)),norm_div,norm_mul,Cross.cross,Cross.left,Cross.right,
    mul_comm (leftWave ((frame (e u)).inner k) (horizonScale (e u) * r))
      (rightWave ((frame (e τ)).inner k) (horizonScale (e τ) * r))]
  exact div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (half_pos hp) hp)
    (mul_le_mul (ha.trans hx) hy hp.le (norm_nonneg _))

/-- Continuity of the outgoing reflection ratio at fixed frequency and radius. -/
theorem p_cont (he : ContinuousFamily e s) (ht : τ ∈ s) (hk : 0 < k) (hr : 1 < r) :
    ContinuousWithinAt (fun u => (frame (e u)).p k (horizonScale (e u) * r)) s τ := by
  have hh := (Cross.outer_zero he ht hk hr).norm
  rw [norm_zero] at hh
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hh
  filter_upwards with u
  have hx := outer_size ((frame (e u)).out hk) (horizonScale_pos (e u))
    (lt_mul_of_one_lt_right (horizonScale_pos (e u)) hr)
  have hy := outer_size ((frame (e τ)).out hk) (horizonScale_pos (e τ))
    (lt_mul_of_one_lt_right (horizonScale_pos (e τ)) hr)
  simp only [Modes.p,outerRatio,div_sub_div _ _ (norm_pos_iff.mp (zero_lt_one.trans_le hx))
    (norm_pos_iff.mp (zero_lt_one.trans_le hy)),norm_div,norm_mul,
    Cross.cross,Cross.left,Cross.right]
  rw [mul_comm (leftWave ((frame (e u)).outer k) (horizonScale (e u) * r)),norm_sub_rev]
  exact div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le hx hy)

end ContinuousFamily
end HawkingRadiation.Response
