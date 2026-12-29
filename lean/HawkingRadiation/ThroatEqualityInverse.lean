import HawkingRadiation.DensityCoreRigidity

/-! # Inverting the sharp optical trajectory

The one-sided secant estimate transports the upper bound on the
optical coordinate to every moving radial point. No monotonicity of
the optical density is required.
-/

open Filter MeasureTheory Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation

namespace Density

open Throat

variable {s z : ℝ}

theorem Z_strict : StrictAntiOn Z (Ioi 0) := by
  intro a ha b _ hab
  have hp := AStar_pos
  have hb : 0 < 4*π := by positivity
  have hw := sub_pos.mpr (one_lt_exp_iff.mpr (mul_pos hb (show 0 < a from ha)))
  exact div_lt_div_of_pos_left hb (mul_pos hp hw) (mul_lt_mul_of_pos_left
    (sub_lt_sub_right (exp_lt_exp.mpr (mul_lt_mul_of_pos_left hab hb)) _) hp)

theorem Z_surj (hz : 0 < z) : ∃ s > 0, Z s = z := by
  have hp := AStar_pos
  let c := 4*π/(AStar*z)+1
  have hc : 1 < c := lt_add_of_pos_left _ (by positivity)
  have he := zero_lt_one.trans hc
  refine ⟨log c/(4*π),div_pos (log_pos hc) (by positivity),?_⟩
  rw [Z,mul_div_cancel₀ _ (by positivity),exp_log he]
  unfold c
  rw [add_sub_cancel_right]
  field_simp

theorem W_radial (hs : 0 < s) : W s / AStar = 4*π*Z s + AStar*(Z s)^2 := by
  have hp := AStar_pos
  have hg := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < 4*π*s by positivity))
  unfold W Z
  field_simp
  ring

section

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
    {ι : Type*} {p : Filter ι} {n : ι → ℕ} {x : ι → ℝ}
    (h : Sharp e t u r) (hn : Tendsto n p atTop) (hx : Tendsto x p (𝓝 z))

include h hn hx

theorem Sharp.lapse_at_scale (hz : 0 < z) :
    Tendsto (fun i => (e (n i)).A (1+t (n i)*x i)) p (𝓝 AStar) := by
  have ha := moving_lapse h.limit h.profile
    (fun s hs => h.radius (zero_lt_one.trans_le hs)) (half_pos hz)
  have hb := (h.limit.cold.comp hn).mul hx
  rw [zero_mul] at hb
  refine (ha.comp hn).squeeze' (h.limit.fixed.comp hn) ?_ ?_
  · filter_upwards [hx.eventually_const_lt (half_lt_self hz)] with i hi
    have ht := scale_pos h.limit.scale (n i)
    have hh := mul_le_mul_of_nonneg_left hi.le ht.le
    have hg := mul_pos ht (half_pos hz)
    exact (e (n i)).lapse_mono (show 1 ≤ 1+z/2*t (n i) by linarith)
      (show 1 ≤ 1+t (n i)*x i by linarith) (by linarith)
  filter_upwards [hb.eventually_lt_const (by norm_num : (0:ℝ) < 1/100),
    hx.eventually_const_lt hz] with i hi hp
  have ht := scale_pos h.limit.scale (n i)
  exact (e (n i)).lapse_mono (show 1 ≤ 1+t (n i)*x i by linarith [mul_pos ht hp])
    (show (1:ℝ) ≤ 101/100 by norm_num) (by simp only [Function.comp_apply] at hi; linarith)

/-- A fixed early point a brackets all tested radii from above.
The right endpoint b can be taken arbitrarily close to s. -/
theorem Sharp.inverse_upper (hs : 0 < s) (he : Z s = z) :
    Tendsto (fun i => max (y (e (n i)) (1+t (n i)*x i)) s) p (𝓝 s) := by
  apply tendsto_order.mpr
  refine ⟨fun _ ha => .of_forall fun _ => ha.trans_le (le_max_right _ _),?_⟩
  intro c hc
  obtain ⟨b,hb,hc'⟩ := exists_between hc
  have hp := hs.trans hb
  let a := s/2
  have ha : 0 < a := half_pos hs
  have hh : a < s := half_lt_self hs
  have hu : z < Z a := he ▸ Z_strict ha hs hh
  have hv : Z b < z := he ▸ Z_strict hs hp hb
  have ht := (h.y_upper ha).add (((h.collapse ha).pow 6).mul_const (b-a))
  have hg := ht.eventually_lt_const (show a+1^6*(b-a) < c by linarith)
  filter_upwards [hn.eventually h.profile,hn.eventually (h.start.eventually_lt_const ha),
    hx.eventually_lt ((h.radius ha).comp hn) hu,
    ((h.radius hp).comp hn).eventually_lt hx hv,hn.eventually hg] with i hi hi' h₁ h₂ h₃
  simp only [Function.comp_apply] at h₁ h₂
  rw [lt_div_iff₀ hi.pos] at h₁
  rw [div_lt_iff₀ hi.pos] at h₂
  have hmem : 1+t (n i)*x i ∈ Icc (r (n i) b) (r (n i) a) := by
    constructor <;> linarith only [h₁,h₂]
  obtain ⟨v,hv',he'⟩ := intermediate_value_Icc' (hh.trans hb).le
    (hi.cont.mono (fun _ hx' => hi'.le.trans hx'.1)) hmem
  have hr := zero_lt_one.trans (hi.region a hi'.le).1
  apply max_lt _ hc
  rw [← he']
  apply (hi.secant hi'.le hv'.1).trans_lt
  exact lt_of_le_of_lt (add_le_add (le_max_left _ _)
    (mul_le_mul_of_nonneg_left (sub_le_sub_right hv'.2 a) (by positivity))) h₃

end
end Density

namespace Density
open Throat

theorem speed_bound_at_scale {e : Exterior} {t z : ℝ} (ht : 0 < t)
    (hc : e.τ = 4*π*t) (hz : 0 ≤ z) :
    e.g (1+t*z)/t^2 ≤ 4*π*z + e.A (1+t*z)*z^2 + 4*t*z^2*(4*π+7*z) := by
  let r := 1+t*z
  have hr : 1 ≤ r := le_add_of_nonneg_right (by positivity)
  have he := e.Dcore_upper hr
  have ha := e.A_pos hr
  have hg := mul_nonneg ha.le (e.g_nonneg hr)
  have hh := (le_mul_of_one_le_left hg (one_le_pow₀ (n := 2) hr)).trans he
  unfold Exterior.allowance at hh
  rw [hc,show r-1=t*z by unfold r; ring] at hh
  change e.g r/_ ≤ 4*π*z + e.A r* z^2 + _
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ha
  linarith only [hh]

theorem speed_floor_at_scale {e : Exterior} {t r s : ℝ} (ht : 0 < t)
    (hc : e.τ = 4*π*t) (hr : 1 < r) :
    W (max (y e r) s)/(r^2*e.A r) ≤ e.g r/t^2 := by
  have hy := y_pos e hr
  have ha := e.A_pos hr.le
  have hp := zero_lt_one.trans hr
  have hh := W_diff hy (hy.trans_le (le_max_left (y e r) s))
    (le_refl 0) (sub_nonpos.mpr (le_max_left _ _))
  have he := D_eq hr hc
  unfold Exterior.Dcore Exterior.potential at he
  apply (div_le_div_of_nonneg_right (show W (max (y e r) s) ≤ W (y e r) by linarith)
    (by positivity : 0 ≤ r^2*e.A r)).trans_eq
  field_simp
  linarith only [he]

variable {e : ℕ → Exterior} {t u : ℕ → ℝ} {r : ℕ → ℝ → ℝ}
    {ι : Type*} {p : Filter ι} {n : ι → ℕ} {x : ι → ℝ}
    (h : Sharp e t u r) (hn : Tendsto n p atTop) (hx : Tendsto x p (𝓝 z))

include h hn hx

theorem Sharp.speed_at_scale (hz : 0 < z) :
    Tendsto (fun i => (e (n i)).g (1+t (n i)*x i)/t (n i)^2) p
      (𝓝 (4*π*z+AStar*z^2)) := by
  obtain ⟨s,hs,he⟩ := Z_surj hz
  have hc := (dW hs).choose_spec.1.continuousAt.tendsto.comp (h.inverse_upper hn hx hs he)
  have ha := h.lapse_at_scale hn hx hz
  have ht := h.limit.cold.comp hn
  have hr := (ht.mul hx).const_add 1
  rw [zero_mul,add_zero] at hr
  have hl := hc.div ((hr.pow 2).mul ha) (by simpa using AStar_pos.ne')
  rw [one_pow,one_mul,W_radial hs,he] at hl
  have hu := ((hx.const_mul (4*π)).add (ha.mul (hx.pow 2))).add
    (((ht.const_mul 4).mul (hx.pow 2)).mul ((hx.const_mul 7).const_add (4*π)))
  rw [mul_zero,zero_mul,zero_mul,add_zero] at hu
  refine hl.squeeze' hu ?_ ?_
  · filter_upwards [hx.eventually_const_lt hz] with i hi
    have hp := scale_pos h.limit.scale (n i)
    exact speed_floor_at_scale hp (h.limit.scale _) (lt_add_of_pos_right _ (mul_pos hp hi))
  filter_upwards [hx.eventually_const_lt hz] with i hi
  exact speed_bound_at_scale (scale_pos h.limit.scale _) (h.limit.scale _) hi.le

omit hx in
theorem Sharp.speed_at_zero (hx : Tendsto x p (𝓝[≥] 0)) :
    Tendsto (fun i => (e (n i)).g (1+t (n i)*x i)/t (n i)^2) p (𝓝 0) := by
  obtain ⟨hz,hx'⟩ := tendsto_nhdsWithin_iff.mp hx
  have ht := h.limit.cold.comp hn
  have hu := ((hz.const_mul (4*π)).add (hz.pow 2)).add
    (((ht.const_mul 4).mul (hz.pow 2)).mul ((hz.const_mul 7).const_add (4*π)))
  norm_num at hu
  refine tendsto_const_nhds.squeeze' hu ?_ ?_
  · filter_upwards [hx'] with i hi
    have hp := scale_pos h.limit.scale (n i)
    exact div_nonneg ((e _).g_nonneg (le_add_of_nonneg_right (mul_nonneg hp.le hi))) (sq_nonneg _)
  filter_upwards [hx'] with i hi
  have hp := scale_pos h.limit.scale (n i)
  apply (speed_bound_at_scale hp (h.limit.scale _) (show 0 ≤ x i from hi)).trans
  exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left (sq_nonneg _)
    ((e _).lapse_le_one (le_add_of_nonneg_right (mul_nonneg hp.le hi))))) le_rfl

end Density

end HawkingRadiation
