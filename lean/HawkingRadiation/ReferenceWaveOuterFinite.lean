import HawkingRadiation.ReferenceWaveOuterVariation

/-! # The finite Schwarzschild wall response in thermal units -/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

def integralPart (m k : ℝ) :=
  regular (density1 m k) (density0 m k) 12 (k^2) (drift k m)

def finitePart (m k : ℝ) :=
  m*integralPart m k - (k*12)^2 + (m*(π*k))^2

variable {t μ : ℕ → ℝ} {k x y m r : ℝ}
  {w : ∀ n, Wave (schwarzschild (t n*μ n)) k (Ioi (t n*μ n))}

theorem majorize {t : ℝ} (ht : 0 < t) (hx : t*12 ≤ x) (k : ℝ) :
    rem k (t*12) x ≤ (145*k^2*144)*(t/x)*√(t/x)+12*bounded k*t := by
  have hp : 0 < x := by linarith
  have hv : 0 < t/x := by positivity
  have he : 25+60*log (x/(t*12)) ≤ 145*√(x/t) := by
    have hh := log_le_sub_one_of_pos (sqrt_pos_of_pos (div_pos hp ht))
    rw [log_sqrt (div_nonneg hp.le ht.le)] at hh
    have hu := log_le_log (by positivity : 0 < x/(t*12))
      (div_le_div_of_nonneg_left hp.le ht (by linarith) : x/(t*12) ≤ x/t)
    linarith only [hh,hu,sqrt_nonneg (x/t)]
  unfold rem
  refine add_le_add (le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ k^2*(t*12)^2)) (sq_nonneg _)) ?_)
    (by exact le_of_eq (by ring))
  rw [show x/t = (t/x)⁻¹ by rw [inv_div],sqrt_inv]
  have hs := sqrt_pos_of_pos hv
  field_simp
  rw [sq_sqrt hv.le]
  field_simp
  norm_num

namespace Track
variable (h : Track w m)
include h

theorem flat_start (hy : 0 < y) : Tendsto (fun n => flat k (t n*y)) atTop (𝓝 (k^2)) := by
  have hk := h.positive
  have hh := (h.cold.mul_const y).const_mul (9*k^3)
  rw [zero_mul,mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards with n
  have ht := h.time n
  have hr := mul_pos ht hy
  rw [Real.dist_eq,flat,show 3*(1-sinc (k*(t n*y))^2)/(t n*y)^2-k^2 =
    3*(1-sinc (k*(t n*y))^2-(k*(t n*y))^2/3)/(t n*y)^2 by field_simp,
    abs_div,abs_of_pos (sq_pos_of_pos hr),abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),
    div_le_iff₀ (sq_pos_of_pos hr)]
  exact (mul_le_mul_of_nonneg_left (sinc_local (mul_pos hk hr)).2
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

theorem start_density (hy : 12 < y) :
    Tendsto (fun n => Schwarzschild.weight (w n) (t n*y)-flat k (t n*y)) atTop
      (𝓝 (density0 m k y)) := by
  have hp : 0 < y := by linarith
  have hh := (((h.mass.const_mul 4).div_const y).const_sub 3).mul
    ((h.start_variation hy.le).neg.mul ((h.start_field hy.le).add_const 1))
  rw [show (1:ℝ)+1=2 by norm_num] at hh
  apply ((hh.div_const (y^2)).sub (h.flat_start hp)).congr'
  filter_upwards with n
  have ht := h.time n
  unfold Schwarzschild.weight
  field_simp
  ring

theorem fixed_density (hr : 0 < r) :
    Tendsto (fun n => (Schwarzschild.weight (w n) r-flat k r)/t n) atTop
      (𝓝 (density1 m k r)) := by
  have hh := ((((h.variation hr).const_mul 3).mul
    ((h.fixed_field hr).add_const (sinc (k*r)))).neg.sub
    (((h.mass.const_mul 4).div_const r).mul (((h.fixed_field hr).pow 2).const_sub 1))).div_const
      (r^2)
  apply hh.congr'
  filter_upwards with n
  have ht := h.time n
  unfold Schwarzschild.weight flat
  field_simp
  ring

theorem integral_limit :
    Tendsto (fun n => (Schwarzschild.costIntegral (w n) (t n*12) - π*k -
        drift k (μ n)*t n*log (1/t n))/t n)
      atTop (𝓝 (integralPart m k)) := by
  have hk := h.positive
  have ha : Tendsto (fun n => t n*12/t n) atTop (𝓝 12) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_left₀ _ (h.time n).ne').symm)
  have hc : Tendsto (fun n => drift k (μ n)) atTop (𝓝 (drift k m)) :=
    h.mass.const_mul (11/3*k^2)
  have hh : (∫ x in Ioi (0:ℝ), flat k x) = π*k := Schwarzschild.flat_scaled hk
  simp_rw [← hh]
  refine regular_limit (u := fun n => Schwarzschild.weight (w n)) (v := fun _ => flat k)
    (J := 6*k^2) (K := 145*k^2*144) (M := 12*bounded k) (L := 12*(144*k+16))
    h.cold ha hc (by norm_num) (by unfold bounded force; positivity) (by positivity)
    (by positivity) ?_ (fun _ hx => h.flat_start hx) (fun _ hx => h.fixed_density hx)
    (fun _ hy => h.start_density hy)
  filter_upwards [h.shrinking.eventually_lt_const zero_lt_one] with n hn
  have ht := h.time n
  have hu := h.cut n
  refine ⟨ht,by linarith,hn.le,
    (Schwarzschild.weight_continuous (w n) hu.mass hu.inside).mono Icc_subset_Ici_self,
    Schwarzschild.weight_integrable hu.wall hu.mass hu.inside (by linarith [hu.mass,hu.gap]) hk,
    ?_,flat_integrable hk,fun _ hx => flat_bound hk hx,?_,?_⟩
  · intro x hx
    have hp : 0 < x := hx
    apply ContinuousAt.continuousWithinAt
    unfold flat
    fun_prop (disch := positivity)
  · intro x hx
    rw [show drift k (μ n)*(t n/x) = drift k (t n*μ n)/x by unfold drift; ring]
    exact (hu.near hx.1.le hx.2).trans (majorize ht hx.1.le k)
  intro x hx
  exact (hu.far hn.le hx.le).trans_eq (by ring)

end Track

theorem wall_limit {N : ℕ → ℝ → ℝ} (hw : Wall t (fun n => t n*12) μ N m)
    (ht : Tendsto t atTop (𝓝 0)) (hk : 0 < k) :
    Tendsto (fun n => (N n k - 1 - π*k*(t n*μ n) -
      11/3*k^2*(t n*μ n)^2*log (1/t n))/t n^2) atTop (𝓝 (finitePart m k)) := by
  let v (n : ℕ) := Classical.choice (hw.solutions n k hk)
  have h : Track (fun n => (v n).w) m :=
    ⟨fun n => ⟨hk,(hw.m_pos n).le,hw.inside n,hw.gap n,(v n).reflecting⟩,hw.scale,ht,hw.limit⟩
  have hn : Tendsto (fun n => N n k) atTop (𝓝 1) := by
    have hh := ((hw.pointwise hk).mul ht).add_const 1
    rw [mul_zero,zero_add] at hh
    apply hh.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (hw.scale n).ne',sub_add_cancel]
  have hh := ((hw.limit.mul h.integral_limit).sub_const ((k*12)^2)).add
    (((hw.pointwise hk).pow 2).div hn one_ne_zero)
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards with n
  have hp := hw.scale n
  have he := Schwarzschild.inverse_density (v n).w (v n).reflecting (v n).outgoing
    (hw.m_pos n).le hk (hw.inside n) (hw.cut n)
  rw [(v n).density] at he
  have hq := (hw.density_mem n hk).1
  unfold Schwarzschild.costIntegral drift
  rw [Pi.div_apply]
  field_simp
  field_simp at he
  linarith only [he]

end HawkingRadiation.ReferenceWave.Outer
