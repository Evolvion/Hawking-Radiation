import HawkingRadiation.ChargedPole
import HawkingRadiation.ChargedScale

/-! # The regularized charged wall integral -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

def density1 (k x : ℝ) := 2*Outer.density1 2 k x-8*pole k x
def integralPart (k : ℝ) := regular (density1 k) (density0 k) 12 (2*k^2) (12*k^2)
def outerPart (k : ℝ) := integralPart k - (k*12)^2 + (2*(π*k))^2

variable {e : ℕ → Exterior} {t τ D N : ℕ → ℝ} {k x y r : ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Sequence
variable (h : Sequence w τ)
include h

theorem compare :
    ∃ v : ∀ n, Wave (schwarzschild (t n*mass (τ n))) k (Ioi (t n*mass (τ n))),
      Outer.Track v 2 := by
  choose v hv using fun n => (h.cut n).companion h.positive
  exact ⟨v,hv,h.time,h.cold,h.M⟩

theorem start_density (hy : 12 < y) :
    Tendsto (fun n => cost (τ n) (w n) (t n*y)-mass (τ n)*ReferenceWave.Outer.flat k (t n*y))
      atTop (𝓝 (density0 k y)) := by
  obtain ⟨_,hv⟩ := h.compare
  have hp : 0 < y := by linarith
  have hc : Tendsto (fun n => coeff (τ n) (1/y)) atTop (𝓝 (6-24/y+30/y^2-12/y^3)) := by
    rw [show 6-24/y+30/y^2-12/y^3 = coeff 0 (1/y) by unfold coeff bracket mass charge; ring]
    exact (show Continuous (fun z => coeff z (1/y)) by
      unfold coeff bracket mass charge; fun_prop).continuousAt.tendsto.comp h.limit
  have hh := hc.mul ((h.start_variation hy.le).neg.mul ((h.start_field hy.le).add_const 1))
  rw [show (1:ℝ)+1=2 by norm_num] at hh
  apply ((hh.div_const (y^2)).sub (h.M.mul (hv.flat_start hp))).congr'
  filter_upwards with n
  have ht := h.time n
  rw [cost,show t n/(t n*y)=1/y by field_simp]
  field_simp
  ring

theorem gap_limit {v : ∀ n, Wave (schwarzschild (t n*mass (τ n))) k (Ioi (t n*mass (τ n)))}
    (hv : Outer.Track v 2) (hr : 0 < r) :
    Tendsto (fun n => ((w n).w.u r-(v n).u r)/t n) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => t n*log (t n)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using continuous_mul_log.continuousAt.tendsto.comp h.cold
  have hh := ((h.cold.mul_const (1+log r-log 12)).sub hl).const_mul (16*k^2)
  rw [zero_mul,sub_zero,mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h.shrinking.eventually_lt_const hr] with n hn
  have ht := h.time n
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos ht,div_le_iff₀ ht]
  apply ((h.cut n).field_gap (hv.cut n) hn.le).trans_eq
  rw [log_div hr.ne' (by positivity),log_mul ht.ne' (by norm_num)]
  ring

set_option maxHeartbeats 600000 in
theorem fixed_density (hr : 0 < r) :
    Tendsto (fun n => (cost (τ n) (w n) r-mass (τ n)*ReferenceWave.Outer.flat k r)/t n)
      atTop (𝓝 (density1 k r)) := by
  obtain ⟨v,hv⟩ := h.compare
  have hh := h.gap_limit hv hr
  have hf : Tendsto (fun n => (w n).w.u r) atTop (𝓝 (sinc (k*r))) := by
    have hu := (hh.mul h.cold).add (hv.fixed_field hr)
    rw [zero_mul,zero_add] at hu
    apply hu.congr'
    filter_upwards with n
    rw [div_mul_cancel₀ _ (h.time n).ne',sub_add_cancel]
  have hc : Tendsto (fun n => charge (τ n)*bracket (τ n) (t n/r)) atTop (𝓝 8) := by
    have hs := ((h.M.mul (h.cold.div_const r)).const_mul 15).const_sub 8
    have he := (h.limit.const_sub 1).mul (hs.add (((h.limit.const_sub 1).const_mul 12).mul
      ((h.cold.div_const r).pow 2)))
    norm_num at he
    apply he.congr'
    filter_upwards with n
    unfold bracket charge
    ring
  have hu := ((h.M.mul (h.cold.div_const r)).const_mul 4).const_sub 3
  have hg := ((((hu.mul hh).mul (hf.add (hv.fixed_field hr))).div_const (r^2)))
  norm_num at hg
  have he := (h.M.mul ((hv.fixed_density hr).sub hg)).sub
    ((hc.mul ((hf.pow 2).const_sub 1)).div_const (r^3))
  rw [sub_zero,show 8*(1-sinc (k*r)^2)/r^3 = 8*pole k r by unfold pole; ring] at he
  apply he.congr'
  filter_upwards with n
  have ht := h.time n
  unfold cost coeff Schwarzschild.weight
  field_simp
  ring

theorem drift_limit : Tendsto (fun n => drift (τ n) k) atTop (𝓝 (12*k^2)) := by
  rw [show 12*k^2=drift 0 k by unfold drift mass charge; ring]
  exact (show Continuous (fun z => drift z k) by
    unfold drift mass charge; fun_prop).continuousAt.tendsto.comp h.limit

theorem integral_limit :
    Tendsto (fun n => ((∫ r in Ioi (t n*12), cost (τ n) (w n) r) - mass (τ n)*(π*k) -
        drift (τ n) k*t n*log (1/t n))/t n)
      atTop (𝓝 (integralPart k)) := by
  have hk := h.positive
  have ha : Tendsto (fun n => t n*12/t n) atTop (𝓝 12) :=
    tendsto_const_nhds.congr' (.of_forall fun n => (mul_div_cancel_left₀ _ (h.time n).ne').symm)
  obtain ⟨_,hv⟩ := h.compare
  have hh (n : ℕ) : (∫ x in Ioi (0:ℝ), mass (τ n)*ReferenceWave.Outer.flat k x) =
      mass (τ n)*(π*k) := by rw [integral_const_mul,show (∫ x in Ioi (0:ℝ),
        ReferenceWave.Outer.flat k x) = π*k from Schwarzschild.flat_scaled hk]
  simp_rw [← hh]
  refine regular_limit (u := fun n => cost (τ n) (w n)) (v := fun n r =>
    mass (τ n)*ReferenceWave.Outer.flat k r) (J := 12*k^2) (K := nearC k)
    (M := boundedC k) (L := farC k) h.cold ha h.drift_limit (by norm_num)
    (by unfold boundedC Outer.bounded Outer.force; positivity)
    (by unfold nearC poleC localC Outer.force; positivity) (by positivity) ?_
    (fun _ hx => h.M.mul (hv.flat_start hx)) (fun _ hx => h.fixed_density hx)
    (fun _ hy => h.start_density hy)
  filter_upwards [h.shrinking.eventually_lt_const zero_lt_one] with n hn
  have ht := h.time n
  have hu := h.cut n
  refine ⟨ht,by linarith,hn.le,hu.cost_cont.mono Icc_subset_Ici_self,hu.integral_bound.1,
    ?_,(Outer.flat_integrable hk).const_mul _,?_,fun _ hx => hu.near_wall hx.1.le hx.2,
    fun _ hx => hu.far_wall hn.le hx.le⟩
  · intro x hx
    have hp : 0 < x := hx
    apply ContinuousAt.continuousWithinAt
    unfold ReferenceWave.Outer.flat
    fun_prop (disch := positivity)
  intro x hx
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hu.M.1)]
  exact (mul_le_mul hu.M.2 (Outer.flat_bound hk hx) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem n_limit : Tendsto N atTop (𝓝 1) := by
  have hh := h.cold.const_mul (2*firstWall k)
  rw [mul_zero] at hh
  rw [tendsto_iff_dist_tendsto_zero]
  refine tendsto_const_nhds.squeeze' hh (.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h.shrinking.eventually_lt_const zero_lt_one] with n hn
  rw [Real.dist_eq]
  exact (h.cut n).first_bound hn.le

theorem first_limit : Tendsto (fun n => (N n-1)/t n) atTop (𝓝 (2*(π*k))) := by
  have hl : Tendsto (fun n => t n*log (1/t n)) atTop (𝓝 0) := by
    simpa [Function.comp_def,one_div] using
      (continuous_mul_log.continuousAt.tendsto.comp h.cold).neg
  have hh := (((h.integral_limit.mul h.cold).add (h.M.mul_const (π*k))).add
    (h.drift_limit.mul hl)).sub (h.cold.mul_const ((k*12)^2))
  have he := h.n_limit.mul hh
  rw [mul_zero,zero_add,mul_zero,add_zero,zero_mul,sub_zero,one_mul] at he
  apply he.congr'
  filter_upwards with n
  have hu := (h.cut n).inverse
  have hp := h.time n
  have hq := (h.cut n).density_mem.1
  field_simp
  field_simp at hu
  linarith only [hu]

theorem wall_limit :
    Tendsto (fun n => (N n-1-mass (τ n)*(π*k)*t n-
       drift (τ n) k*t n^2*log (1/t n))/t n^2) atTop (𝓝 (outerPart k)) := by
  have hh := (h.integral_limit.sub_const ((k*12)^2)).add
    ((h.first_limit.pow 2).div h.n_limit one_ne_zero)
  rw [div_one] at hh
  apply hh.congr'
  filter_upwards with n
  have hp := h.time n
  have he := (h.cut n).inverse
  have hq := (h.cut n).density_mem.1
  rw [Pi.div_apply]
  field_simp
  field_simp at he
  linarith only [he]

end Sequence
end HawkingRadiation.Charged
