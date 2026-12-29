import HawkingRadiation.ChargedLead
import HawkingRadiation.ChargedDensity

/-! # The charged response and an absolute thermal majorant -/

open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.Charged
open Transfer hiding start
open Throat hiding kernel
open ReferenceWave ReferenceWave.AtCut

def response (k : ℝ) := outerPart k+Inner.finitePart 2 1 0 (Layer.RN 0) k

def residual (τ t k D : ℝ) :=
  (D-1-(mass τ*(π*k)+loss k)*t-(drift τ k+12*k^2)*t^2*log (1/t))/t^2

def control (k : ℝ) := secondWall k + coreBound 1 (2*firstWall k) k

theorem tame_control : Tame control :=
  tame_secondWall.add (tame_core ((Tame.const 2).mul tame_firstWall) 1)

theorem lead_exact {e : Exterior} {t τ r : ℝ} (h : Family e t τ) (hr : 2 ≤ r) :
    lead e.g r = log (1+τ/(r-1))/τ := by
  have hp := h.charge.1
  have he (x : ℝ) (hx : x ∈ Ici r) : travel e.g x = 1/((x-1)*(x-1+τ)) := by
    have hu : 0 < x-1 := by linarith [show r ≤ x from hx]
    have hv : 0 < x := by linarith
    rw [travel,h.metric,Layer.RN]
    have hw : 0 < x-(1-τ) := by linarith
    field_simp
    ring
  have hd (x : ℝ) (hx : x ∈ Ici r) : HasDerivAt (fun z => -(log (1+τ/(z-1)))/τ)
      (travel e.g x) x := by
    have hu : 0 < x-1 := by linarith [show r ≤ x from hx]
    have hv := ((hasDerivAt_const _ τ).fun_div ((hasDerivAt_id' x).sub_const 1) hu.ne').const_add 1
    apply ((hv.log (by positivity)).neg.div_const τ).congr_deriv
    rw [he x hx]
    field_simp
    ring
  have hn (x : ℝ) (hx : x ∈ Ioi r) : 0 ≤ travel e.g x := by
    have hu : 0 < x-1 := by linarith [show r < x from hx]
    rw [he x (show r ≤ x from le_of_lt hx)]
    positivity
  have ht : Tendsto (fun z : ℝ => -(log (1+τ/(z-1)))/τ) atTop (𝓝 0) := by
    have hh : Tendsto (fun x : ℝ => τ/(x-1)) atTop (𝓝 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      simp_rw [sub_eq_add_neg]; exact tendsto_atTop_add_const_right _ _ tendsto_id
    have hv := (((hh.const_add 1).log (by norm_num)).neg.div_const τ)
    simpa using hv
  rw [lead,integral_Ioi_of_hasDerivAt_of_nonneg' hd hn ht]
  ring

theorem shift_zero {e : Exterior} {t τ : ℝ} (h : Family e t τ) :
    shift e t τ = 0 := by
  rw [shift,lead_exact h (by norm_num),start]
  norm_num
  rw [h.scale]
  ring

theorem inner_drift (k : ℝ) : Inner.drift 1 0 k=12*k^2 := by
  unfold Inner.drift Finite.bMinus
  ring

theorem Cut.residual_bound {e : Exterior} {t τ k D N : ℝ} {w : Probe e t k D N}
    (h : Cut w τ) (ha : t*12 ≤ 1) : |residual τ t k D| ≤ control k := by
  have ht := h.time
  have hu := h.second_bound ha
  have hv := replacement w h.toCoreData h.freq (by linarith) h.density_mem (h.first_bound ha)
  rw [h.lapse,shift_zero h.toFamily,div_one,inner_drift] at hv
  rw [residual,abs_div,abs_of_pos (sq_pos_of_pos ht),div_le_iff₀ (sq_pos_of_pos ht),
    control,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2]

variable {e : ℕ → Exterior} {t τ D N : ℕ → ℝ} {k x y r : ℝ}
  {w : ∀ n, Probe (e n) (t n) k (D n) (N n)}

namespace Sequence
variable (h : Sequence w τ)
include h

theorem lead_limit (hr : 2 ≤ r) :
    Tendsto (fun n => lead (e n).g r) atTop (𝓝 (1/(r-1))) := by
  have hp : 0 < r-1 := by linarith
  have ht : Tendsto (fun n => τ n/(r-1)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall fun n => div_pos (h.cut n).charge.1 hp⟩
    simpa using h.limit.div_const (r-1)
  have hl := ((hasDerivAt_log one_ne_zero).tendsto_slope_zero_right.comp ht)
  rw [inv_one] at hl
  apply (hl.div_const (r-1)).congr'
  filter_upwards with n
  have hu := (h.cut n).charge.1
  rw [lead_exact (h.cut n).toFamily hr]
  simp only [Function.comp_apply,smul_eq_mul,log_one,sub_zero]
  field_simp

theorem path : Path w τ 1 1 0 (Layer.RN 0) := by
  refine ⟨fun n => (h.cut n).toCoreData,h.positive,h.cold,
    tendsto_const_nhds.congr' (.of_forall fun n => (h.cut n).lapse.symm),
    tendsto_const_nhds.congr' (.of_forall fun n => (shift_zero (h.cut n).toFamily).symm),?_,?_,?_⟩
  · have hh := h.lead_limit (by norm_num : (2:ℝ) ≤ 2)
    rw [show (2:ℝ)-1=1 by norm_num] at hh
    exact hh.congr' (.of_forall fun n => sub_eq_zero.mp (shift_zero (h.cut n).toFamily))
  · intro r _
    exact (h.metric r).congr' (.of_forall fun n => congrFun (h.cut n).metric.symm r)
  rw [lead_eq (by norm_num)]
  exact h.lead_limit (by norm_num)

theorem response_limit :
    Tendsto (fun n => residual (τ n) (t n) k (D n)) atTop (𝓝 (response k)) := by
  have hi := h.path.power_limit (fun n => (h.cut n).density_mem) h.first_limit
  apply (h.wall_limit.add hi).congr'
  filter_upwards with n
  rw [(h.cut n).lapse,div_one,shift_zero (h.cut n).toFamily,inner_drift,residual]
  ring

end Sequence
end HawkingRadiation.Charged
