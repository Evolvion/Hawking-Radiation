import HawkingRadiation.ReferenceWaveEdge

/-! # The finite perturbation of the harmonic-time rotation

For a fixed positive time the first correction has an initial shift
and an integral term. The singular factor 1/s in that term is
cancelled by the linear zero of the unperturbed second coordinate.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

def radial1 (A s : ℝ) := 4*π/A/(exp (4*π*s)-1)

def drive (A k s u : ℝ) := -(k*(4*radial1 A u)*sin (k*u)*sin (k*(s-u)))

def phase1 (A b k s : ℝ) :=
  k*b*cos (k*s) + ∫ u in (0:ℝ)..s, drive A k s u

def density1 (A b k s : ℝ) :=
  4*(radial1 A s*3*sin (k*s)^2 + phase1 A b k s*(sin (k*s)+sin (k*s)))*W s/A

variable {e : ℕ → Exterior} {t δ μ D N : ℕ → ℝ} {k α A b r s : ℝ} {g : ℝ → ℝ}
  {w : ∀ n, AtCut (e n) (t n) k (D n) (N n)}

theorem start_sine {a : ℕ → ℝ} (ht : ∀ n, 0 < t n) (ha : ∀ n, 0 < a n)
    (hu : Tendsto a atTop (𝓝 0)) (hv : Tendsto (fun n => a n/t n) atTop (𝓝 (1/A)))
    (s k : ℝ) :
    Tendsto (fun n => (sin (k*(s-a n))-sin (k*s))/t n) atTop (𝓝 (cos (k*s)*(-k)*(1/A))) := by
  have hd : HasDerivAt (fun x => sin (k*(s-x))) (cos (k*s)*(-k)) 0 := by
    apply (((hasDerivAt_id' (0:ℝ)).const_sub s).const_mul k).sin.congr_deriv
    norm_num
  have hh := (hd.tendsto_slope_zero_right.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hu,.of_forall fun n => ha n⟩)).mul hv
  apply hh.congr'
  filter_upwards with n
  have hp := ha n
  have he := ht n
  rw [Function.comp_apply,smul_eq_mul,zero_add,sub_zero]
  field_simp

namespace Track
variable (h : Track w δ μ α A b g)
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

end Track
end HawkingRadiation.ReferenceWave.Inner
