import HawkingRadiation.ChargedNear

/-! # The moving endpoint and the charged first variation -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut ReferenceWave.Inner

structure Path {e : ℕ → Exterior} {t D N : ℕ → ℝ} {k : ℝ}
    (w : ∀ n, Probe (e n) (t n) k (D n) (N n)) (δ : ℕ → ℝ)
    (α A b : ℝ) (g : ℝ → ℝ) : Prop where
  profile : ∀ n, CoreData (e n) (t n) α (δ n)
  positive : 0 < k
  cold : Tendsto t atTop (𝓝 0)
  lapse : Tendsto (fun n => (e n).A 1) atTop (𝓝 A)
  offset : Tendsto (fun n => shift (e n) (t n) (δ n)) atTop (𝓝 b)
  startAt : Tendsto (fun n => start (δ n)/t n) atTop (𝓝 (1/A))
  speed : ∀ r, 2 ≤ r → Tendsto (fun n => (e n).g r) atTop (𝓝 (g r))
  tail : Tendsto (fun n => lead (e n).g 12) atTop (𝓝 (lead g 12))

variable {e : ℕ → Exterior} {t δ D N : ℕ → ℝ} {k α A b r : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Path
variable (h : Path w δ α A b g)
include h

theorem floor : 0 < α := (h.profile 0).positive

theorem time (n : ℕ) : 0 < t n := (h.profile n).time

theorem lapse_pos : 0 < A :=
  h.floor.trans_le (ge_of_tendsto h.lapse (.of_forall fun n => (h.profile n).floor))

theorem late : ∀ᶠ n in atTop, k*t n ≤ 1/144 := by
  have hh := h.cold.const_mul k
  rw [mul_zero] at hh
  exact (hh.eventually_lt_const (by norm_num : (0:ℝ)<1/144)).mono fun _ hn => hn.le

theorem edge_slope (hr : r ∈ Icc (2:ℝ) 12) :
    Tendsto (fun n => ((w n).A r-1)/t n) atTop (𝓝 0) := by
  let c := k*12^2*(middleC α*k)/(α/25)
  have hk := h.positive
  have ha := h.floor
  have hc : 0 ≤ c := by unfold c middleC; positivity
  have hh := h.cold.const_mul (c*(12-r))
  rw [mul_zero] at hh
  refine vanish hh ?_
  filter_upwards [h.late] with n hn
  have ht := h.time n
  have hu := varying (F := (w n).A) (C := c*t n^2) hr.2 fun x hx => by
    have he := hr.1.trans hx.1
    have hp : 1 < x := by linarith
    have hx' := zero_lt_one.trans hp
    have hg := ((e n).speed_bounds hp).1
    have hv := ((w n).middle_values (h.profile n) hk hn (r := x) ⟨he,hx.2⟩).2
    refine ⟨_,(w n).dA (h.profile n) hp,?_⟩
    rw [abs_div,abs_of_pos hg,abs_mul,abs_of_pos (by positivity : 0 < k*t n*x^2)]
    have hm : 0 ≤ middleC α := by unfold middleC; positivity
    refine (div_le_div₀ (by positivity) (mul_le_mul
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hx.2 2) (mul_pos hk ht).le)
      hv (abs_nonneg _) (by positivity)) (by positivity) ((h.profile n).middle_floor he)).trans_eq ?_
    unfold c
    ring
  rw [((w n).start_values (h.profile n)).1,abs_sub_comm] at hu
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht]
  exact hu.trans_eq (by ring)

theorem edge_first (hr : r ∈ Icc (2:ℝ) 12) :
    Tendsto (fun n => (w n).A r) atTop (𝓝 1) := by
  have hh := ((h.edge_slope hr).mul h.cold).add_const 1
  rw [zero_mul,zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (h.time n).ne',sub_add_cancel]

theorem edge_second (hr : r ∈ Icc (2:ℝ) 12) :
    Tendsto (fun n => (w n).B r/t n) atTop (𝓝 (k*middle g r)) := by
  let F (n : ℕ) (x : ℝ) := -((w n).B x/t n)
  let G (n : ℕ) (x : ℝ) := k*(w n).A x/((e n).g x*x^2)
  have hk := h.positive
  have ha := h.floor
  have hh : Tendsto (fun n => F n 12-F n r) atTop
      (𝓝 (∫ x in r..12, k*travel g x)) := by
    refine derivative_limit (G := G) (M := k*2/(α/25)) hr.2 (by positivity) ?_ ?_
    · filter_upwards [h.late] with n hn
      have ht := h.time n
      constructor
      · intro x hx
        have hp : 1 < x := by linarith [hr.1,hx.1]
        have hx' := zero_lt_one.trans hp
        have hg := ((e n).speed_bounds hp).1
        exact ((continuousAt_const.mul ((w n).dA (h.profile n) hp).continuousAt).div
          (((e n).dg hp).continuousAt.mul (continuousAt_id.pow 2)) (by dsimp; positivity)).continuousWithinAt
      intro x hx
      have he := hr.1.trans hx.1
      have hp : 1 < x := by linarith
      have hg := ((e n).speed_bounds hp).1
      have hx' := zero_lt_one.trans hp
      constructor
      · apply (((w n).dB (h.profile n) hp).div_const (t n)).neg.congr_deriv
        unfold G
        field_simp
      unfold G
      rw [abs_div,abs_of_pos (by positivity : 0 < (e n).g x*x^2),abs_mul,abs_of_pos hk]
      exact div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left ((w n).bounds (h.profile n) hk hn ⟨hp,hx.2⟩).1 hk.le)
        (by positivity) (((h.profile n).middle_floor he).trans
          (le_mul_of_one_le_right hg.le (one_le_pow₀ hp.le)))
    intro x hx
    have he := hr.1.trans hx.1
    have hx' : 0 < x := by linarith
    have hg : 0 < g x := (by positivity : 0 < α/25).trans_le
      (ge_of_tendsto (h.speed x he) (.of_forall fun n => (h.profile n).middle_floor he))
    have hu := ((h.edge_first ⟨he,hx.2⟩).const_mul k).div ((h.speed x he).mul_const (x^2))
      (by positivity)
    rw [travel,← mul_div_assoc]
    exact hu
  rw [intervalIntegral.integral_const_mul] at hh
  rw [Inner.middle,mul_add]
  apply ((h.tail.const_mul k).add hh).congr'
  filter_upwards with n
  have ht := h.time n
  unfold F
  rw [((w n).start_values (h.profile n)).2.1]
  field_simp
  ring

theorem edge_limit :
    Tendsto (fun n => (1-(w n).E 2)/t n^2) atTop (𝓝 (edgePart g k)) := by
  let F (n : ℕ) (x : ℝ) := (w n).E x/t n^2
  let G (n : ℕ) (x : ℝ) := 4*x^3*((w n).B x/t n)^2
  have hk := h.positive
  have ha := h.floor
  have hh : Tendsto (fun n => F n 12 - F n 2) atTop
      (𝓝 (∫ x in (2:ℝ)..12, 4*x^3*(k*middle g x)^2)) := by
    refine derivative_limit (G := G) (M := 4*12^3*(middleC α*k)^2)
      (by norm_num) (by positivity) ?_ ?_
    · filter_upwards [h.late] with n hn
      have ht := h.time n
      constructor
      · intro x hx
        have hp : 1 < x := by linarith [hx.1]
        have hc := ((w n).dB (h.profile n) hp).continuousAt
        unfold G
        apply ContinuousAt.continuousWithinAt
        fun_prop
      intro x hx
      have hp : 1 < x := by linarith [hx.1]
      have hx' := zero_lt_one.trans hp
      constructor
      · apply (((w n).dE (h.profile n) hp).div_const (t n^2)).congr_deriv
        unfold G
        ring
      have hu := ((w n).middle_values (h.profile n) hk hn hx).2
      have hv : |(w n).B x/t n| ≤ middleC α*k := by
        rwa [abs_div,abs_of_pos ht,div_le_iff₀ ht]
      unfold G
      rw [abs_of_nonneg (by positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx'.le hx.2 3) (by norm_num))
        (by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hv 2)
        (sq_nonneg _) (by norm_num)
    exact fun _ hx => ((h.edge_second hx).pow 2).const_mul _
  apply (hh.sub ((h.tail.const_mul (144*k)).pow 2)).congr'
  filter_upwards with n
  have ht := h.time n
  unfold F
  rw [((w n).start_values (h.profile n)).2.2,static]
  field_simp
  ring

end Path
variable {e : ℕ → Exterior} {t δ D N : ℕ → ℝ} {k α A b r s : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Path
variable (h : Path w δ α A b g)
include h

theorem vanishing_start : Tendsto (fun n => start (δ n)) atTop (𝓝 0) := by
  have hh := h.startAt.mul h.cold
  rw [mul_zero] at hh
  exact hh.congr' (.of_forall fun n => div_mul_cancel₀ _ (h.time n).ne')

theorem fixed_radius (s : ℝ) :
    Tendsto (fun n => (rad (δ n) s-1)/t n) atTop (𝓝 (radial1 A s)) := by
  apply ((tendsto_const_nhds.div h.lapse h.lapse_pos.ne').div_const _).congr'
  filter_upwards with n
  have ht := h.time n
  have ha := (e n).A_pos (r := 1) le_rfl
  rw [Pi.div_apply,rad,add_sub_cancel_left,div_right_comm (δ n),
    show δ n/t n = 4*π/(e n).A 1 by rw [div_eq_div_iff ht.ne' ha.ne']; exact (h.profile n).charge_eq]

theorem fixed_radius_one (s : ℝ) : Tendsto (fun n => rad (δ n) s) atTop (𝓝 1) := by
  have hh := ((h.fixed_radius s).mul h.cold).add_const 1
  rw [mul_zero,zero_add] at hh
  apply hh.congr'
  filter_upwards with n
  rw [div_mul_cancel₀ _ (h.time n).ne',sub_add_cancel]

theorem phase_zero (hs : 0 < s) :
    Tendsto (fun n => (w n).B (rad (δ n) s)) atTop (𝓝 (sin (k*s))) := by
  have hu := ((h.cold.const_mul (phaseC α*k^2)).mul_const s)
  rw [mul_zero,zero_mul] at hu
  have hz : Tendsto (fun n => (w n).B (rad (δ n) s)-sin (k*s)-
      k*t n*shift (e n) (t n) (δ n)) atTop (𝓝 0) := by
    refine vanish hu ?_
    filter_upwards [h.late,h.vanishing_start.eventually_lt_const hs] with n hn hv
    exact (w n).shifted_phase (h.profile n) h.positive hn hv.le
  have hh := (hz.add ((h.cold.const_mul k).mul h.offset)).add_const (sin (k*s))
  simpa only [mul_zero,zero_mul,add_zero,zero_add,sub_add_cancel] using hh

theorem launch (s : ℝ) :
    Tendsto (fun n =>
      ((w n).B 2*cos (k*(s-start (δ n)))+(w n).A 2*sin (k*(s-start (δ n)))
        -sin (k*s))/t n) atTop (𝓝 (k*b*cos (k*s))) := by
  have hu := h.startAt.add h.offset
  have hv := h.vanishing_start.const_sub s
  rw [sub_zero] at hv
  have he := h.cold.const_mul (250*middleC α/α*k^2)
  rw [mul_zero] at he
  have hz : Tendsto (fun n => ((w n).B 2-k*t n*lead (e n).g 2)/t n) atTop (𝓝 0) := by
    refine vanish he ?_
    filter_upwards [h.late] with n hn
    rw [abs_div,abs_of_pos (h.time n),div_le_iff₀ (h.time n)]
    exact ((w n).edge_phase (h.profile n) h.positive hn).trans_eq (by ring)
  have hc := start_sine h.time (fun n => (h.profile n).start_pos)
    h.vanishing_start h.startAt s k
  have hh := (((hz.add (hu.const_mul k)).mul (continuous_cos.continuousAt.tendsto.comp (hv.const_mul k))).add
    ((h.edge_slope (r := 2) (by norm_num)).mul (continuous_sin.continuousAt.tendsto.comp (hv.const_mul k)))).add hc
  rw [show (0+k*(1/A+b))*cos (k*s)+0*sin (k*s)+cos (k*s)*(-k)*(1/A) =
    k*b*cos (k*s) by ring] at hh
  apply hh.congr'
  filter_upwards with n
  have ht := h.time n
  simp only [Function.comp_apply,shift]
  field_simp
  ring

theorem rotation_limit (hs : 0 < s) :
    Tendsto (fun n => ((w n).B (rad (δ n) s)-sin (k*s))/t n) atTop
      (𝓝 (phase1 A b k s)) := by
  let R (n : ℕ) (u : ℝ) := rad (δ n) u
  let F (n : ℕ) (u : ℝ) :=
    ((w n).B (R n u)*cos (k*(s-u)) + (w n).A (R n u)*sin (k*(s-u)))/t n
  let G (n : ℕ) (u : ℝ) := -(k*((R n u^4-1)/t n)*(w n).B (R n u)*sin (k*(s-u)))
  have ha := h.floor
  have hk := h.positive
  have hu : 0 ≤ coreC α := by unfold coreC middleC; positivity
  have hc (n : ℕ) : ContinuousOn (G n) (Icc (start (δ n)) s) := by
    intro x hx
    have hr : ContinuousAt (R n) x := ((h.profile n).drad hx.1).continuousAt
    have hb : ContinuousAt ((w n).B ∘ (R n)) x := ((w n).coreB (h.profile n) hx.1).continuousAt
    exact (((continuousAt_const.mul (((hr.pow 4).sub continuousAt_const).div_const _)).mul
      hb).mul (show ContinuousAt (fun u => sin (k*(s-u))) x by fun_prop)).neg.continuousWithinAt
  have hh : Tendsto (fun n => ∫ u in start (δ n)..s, G n u) atTop
      (𝓝 (∫ u in (0:ℝ)..s, drive A k s u)) := by
    refine move_left hs.le (M := 15*coreC α/α*k^2) (by positivity) h.vanishing_start ?_ ?_
    · filter_upwards [h.late,h.vanishing_start.eventually_lt_const hs] with n hn hv
      have ht := h.time n
      refine ⟨(h.profile n).start_pos.le,hv.le,hc n,?_⟩
      intro x hx
      have hr := (h.profile n).region hx.1.le
      have hr' := zero_lt_one.trans hr.1
      have hf : R n x ^ 4 - 1 ≤ 15*(R n x-1) := by
        have h₃ := pow_le_pow_left₀ hr'.le hr.2 3
        have h₂ := pow_le_pow_left₀ hr'.le hr.2 2
        have hg : rad (δ n) x^3+rad (δ n) x^2+rad (δ n) x+1 ≤ 15 := by linarith [hr.2]
        unfold R
        linarith only [mul_le_mul_of_nonneg_right hg (sub_nonneg.mpr hr.1.le)]
      have hp := one_le_pow₀ hr.1.le (n := 4)
      unfold G
      rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg (mul_nonneg hk.le
        (div_nonneg (sub_nonneg.mpr hp) ht.le))]
      refine (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hf ht.le) hk.le)
          ((w n).core_linear (h.profile n) hk hn hx.1.le) (abs_nonneg _)
          (mul_nonneg hk.le (div_nonneg (mul_nonneg (by norm_num)
            (sub_nonneg.mpr hr.1.le)) ht.le))).trans ?_)
      have hd := (h.profile n).rad_bound hx.1.le
      unfold R
      field_simp
      linarith only [mul_le_mul_of_nonneg_left ((le_div_iff₀ ha).mp hd)
        hu]
    intro x hx
    have hr := h.fixed_radius_one x
    have hv := (h.fixed_radius x).mul ((((hr.pow 3).add (hr.pow 2)).add hr).add_const 1)
    rw [show (1:ℝ)^3+1^2+1+1=4 by norm_num,mul_comm _ (4:ℝ)] at hv
    apply ((((hv.const_mul k).mul (h.phase_zero hx.1)).mul_const (sin (k*(s-x)))).neg).congr'
    filter_upwards with n
    unfold G R
    ring
  apply ((h.launch s).add hh).congr'
  filter_upwards [h.vanishing_start.eventually_lt_const hs] with n hn
  have hd (x : ℝ) (hx : x ∈ uIcc (start (δ n)) s) : HasDerivAt (F n) (G n x) x := by
    rw [uIcc_of_le hn.le] at hx
    have hv := ((hasDerivAt_id' x).const_sub s).const_mul k
    apply ((((w n).coreB (h.profile n) hx.1).fun_mul hv.cos).fun_add
      (((w n).coreA (h.profile n) hx.1).fun_mul hv.sin) |>.div_const (t n)).congr_deriv
    unfold G R
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((hc n).intervalIntegrable_of_Icc hn.le)]
  simp only [F,R,sub_self,mul_zero,cos_zero,sin_zero,mul_one,add_zero,
    at_start (h.profile n).charge.1]
  ring

end Path

end HawkingRadiation.Charged
