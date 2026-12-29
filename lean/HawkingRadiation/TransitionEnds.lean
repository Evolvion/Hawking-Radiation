import HawkingRadiation.TransitionMixed

/-! # The two limits of the mixed transmission -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

private theorem pair_zero {p q : ℝ → ℂ} {l : Filter ℝ}
    (hp : ∀ᶠ r in l, ‖p r‖ < 1) (hq : Tendsto q l (𝓝 0)) :
    Tendsto (fun r => p r*q r) l (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero] at hq ⊢
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hq
  filter_upwards [hp] with x hx
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hx.le

private theorem factor_limit {p q : ℝ → ℂ} {l : Filter ℝ} (ht : 0 < t) (hk : 0 < k)
    (hp : ∀ᶠ r in l, ‖p r‖ < 1) (hq : Tendsto q l (𝓝 0)) :
    Tendsto (fun r => (1-‖q r‖^2)/(4*k^2*t^2*‖1-p r*q r‖^2)) l
      (𝓝 (1/(4*k^2*t^2))) := by
  have hd := ((pair_zero hp hq).const_sub 1).norm.pow 2
  have hn := (hq.norm.pow 2).const_sub 1
  simp only [sub_zero,norm_one,norm_zero,one_pow,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow] at hd hn
  simpa only [mul_one] using! hn.div (hd.const_mul (4*k^2*t^2)) (by positivity)

private theorem pair_limit {p q u : ℝ → ℂ} {l : Filter ℝ} (ht : 0 < t) (hk : 0 < k)
    (hp : ∀ᶠ r in l, ‖p r‖ < 1) (hq : Tendsto q l (𝓝 0)) (hu : Tendsto u l (𝓝 0)) :
    Tendsto (fun r => transmission k t (p r) (q r) - transmission k t (p r) (u r))
      l (𝓝 0) := by
  have hd := (factor_limit ht hk hp hq).sub (factor_limit ht hk hp hu)
  rw [sub_self] at hd
  rw [tendsto_zero_iff_abs_tendsto_zero] at hd ⊢
  refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ hd
  filter_upwards [hp] with x hx
  simp only [Function.comp_apply,transmission,mul_div_assoc,← mul_sub,abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr ⟨by nlinarith [norm_nonneg (p x)],
    by linarith [sq_nonneg ‖p x‖]⟩)

theorem at_horizon (ho : Outgoing P) (hi : Incoming Q) (hj : Incoming Y)
    (ht : 0 < t) (hk : 0 < k) {a : ℝ} (ha : t < a) :
    Tendsto (value P Y) (𝓝[>] t) (𝓝 (P.D Q a)) := by
  have hp : ∀ᶠ x in 𝓝[>] t, ‖outerRatio P x‖ < 1 :=
    by filter_upwards [self_mem_nhdsWithin] with x hx using outer_lt ho ht hx
  have hh := (pair_limit ht hk hp (inner_zero hj ht) (inner_zero hi ht)).add_const (P.D Q a)
  rw [zero_add] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  rw [← value_ratio ho hj ht hk hx,← value_ratio ho hi ht hk hx,
    value_eq ht hk P Q, P.D_wall_independent Q ht hk hx ha, sub_add_cancel]

theorem transmission_comm (k t : ℝ) (p q : ℂ) :
    transmission k t p q = transmission k t q p := by
  unfold transmission
  rw [mul_comm p q,mul_comm (1-‖p‖^2)]

theorem at_infinity {Z : Solution h k (Ioi t)} (ho : Outgoing P) (hz : Outgoing Z)
    (hj : Incoming Y) (hg : Speed g t) (hh : Speed h t)
    (ht : 0 < t) (hk : 0 < k) {a : ℝ} (ha : t < a) :
    Tendsto (value P Y) atTop (𝓝 (Z.D Y a)) := by
  have hp : ∀ᶠ x in atTop, ‖innerRatio Y x‖ < 1 :=
    (eventually_gt_atTop t).mono fun _ hx => inner_lt hj ht hx
  have hd := (pair_limit ht hk hp (outer_zero ho hg hk) (outer_zero hz hh hk)).add_const (Z.D Y a)
  rw [zero_add] at hd
  apply hd.congr'
  filter_upwards [eventually_gt_atTop t] with x hx
  rw [transmission_comm k t (innerRatio Y x) (outerRatio P x),
    transmission_comm k t (innerRatio Y x) (outerRatio Z x),
    ← value_ratio ho hj ht hk hx,← value_ratio hz hj ht hk hx,
    value_eq ht hk Z Y, Z.D_wall_independent Y ht hk hx ha,sub_add_cancel]

end HawkingRadiation.Response
