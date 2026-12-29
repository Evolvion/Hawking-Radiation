import HawkingRadiation.StabilitySpeed

/-! # From the finite cost to a uniform comparison

At a fixed wall the cost need only be bounded from above. Its lower
bound follows from the endpoint inequality at radius 1 + τ. The explicit
thresholds below are convenient for taking a logarithmic rate.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Stability
open Support

variable {e f : Exterior} {ρ s r x y : ℝ}

theorem log_distance (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) :
    |log x-log y| ≤ 2*|x-y| := by
  have hh (u v : ℝ) (hu : 1/2 ≤ u) (hv : 1/2 ≤ v) :
      log u-log v ≤ 2*|u-v| := by
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    rw [← log_div hu'.ne' hv'.ne']
    refine (log_le_sub_one_of_pos (div_pos hu' hv')).trans ?_
    rw [sub_le_iff_le_add,div_le_iff₀ hv']
    linarith only [le_abs_self (u-v),mul_le_mul_of_nonneg_right hv (abs_nonneg (u-v))]
  rw [abs_sub_le_iff]
  exact ⟨hh x y hx hy, by rw [abs_sub_comm x]; exact hh y x hy hx⟩

theorem finite_gap (ht : e.τ ≤ 1/100) (ha : 1/2 ≤ e.A (1+e.τ)) :
    log (e.Mg ρ) - scoreAt e (101/100) ≤ slack lStar (e.Mg ρ) (alpha e) + 4*e.τ := by
  have ht' := e.temperature.1
  have hl : 1 < 1+e.τ := by linarith
  have hr : 1+e.τ ≤ 101/100 := by linarith
  have hA := e.A_pos hl.le
  have hp := div_pos (e.allowance_pos hl.le) hA
  have hu : e.allowance (1+e.τ)/e.A (1+e.τ) ≤ 4*e.τ := by
    rw [div_le_iff₀ hA,Exterior.allowance]
    nlinarith
  have hv := e.endpoint_defect (ρ := ρ) lStar_mem hl hr
  have hh : (e.allowance (1+e.τ)/e.A (1+e.τ))^2 ≤ 4*e.τ :=
    (pow_le_of_le_one hp.le (by linarith) (by decide : (2:ℕ) ≠ 0)).trans hu
  unfold scoreAt alpha
  rw [show frameL = lStar from rfl]
  linarith only [hv,hu,hh,e.innerCost_nonneg hl hr]

theorem mass_of_log (hρ : 60 ≤ ρ) (hh : log (e.Mg ρ)-log muStar ≤ 1/4) : e.Mg ρ ≤ 3 := by
  have hr : 1 ≤ ρ := by linarith
  have hp := zero_lt_one.trans_le ((e.mass_ge_one hr).trans (e.M_le_Mg hr))
  have hs := log_le_sub_one_of_pos (div_pos muStar_pos hp)
  rw [log_div muStar_pos.ne' hp.ne'] at hs
  have hu : 3/4 ≤ muStar/e.Mg ρ := by linarith
  linarith only [(le_div_iff₀ hp).mp hu,muStar_lt_two]

theorem near_of_cost (hs : Small s) (hρ : 60 ≤ ρ)
    (ht : e.τ ≤ s^8/10000) (ha : 1/2 ≤ e.A (1+e.τ))
    (hf : atCut e ρ - cost seriesMoment muStar AStar ≤ penalty * (s^8/10000)) :
    Near e ρ s := by
  have hp := hs.pos
  have hb : s ≤ 1 := by linarith [hs.small]
  have h₈ : s^8 ≤ s^4 := pow_le_pow_of_le_one hp.le hb (by decide)
  have h₄ : s^4 ≤ 1/1000 :=
    (pow_le_of_le_one hp.le hb (by decide : (4:ℕ) ≠ 0)).trans hs.small
  have ht' : e.τ ≤ 1/100 := by linarith
  have ha' : 1/2 ≤ alpha e :=
    ha.trans (e.lapse_mono (show 1 ≤ 1+e.τ by linarith [e.temperature.1])
      (by norm_num : (101/100:ℝ) ∈ Ici (1:ℝ)) (by linarith))
  have hh : slack lStar (e.Mg ρ) (alpha e) + (alpha e-AStar)^2/8 ≤ s^8/10000 := by
    have hu := atCut_support e (show 1 ≤ ρ by linarith)
    rw [excess, add_sub_cancel_right] at hu
    apply le_of_mul_le_mul_left _ penalty_pos
    linarith only [hu,hf]
  have hg := finite_gap (ρ := ρ) ht' ha
  have h₁ : scoreAt e (101/100) ≤ log (e.Mg ρ) := e.endpoint_score lStar_mem hρ
  have hi : |alpha e-AStar| ≤ s^4/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    linarith only [hh,hg,h₁,ht,show 0 ≤ s^8 by positivity]
  have hj : |log (alpha e)-log AStar| ≤ s^4/2 := by
    have hu : 1/2 ≤ AStar := by unfold AStar; linarith [(core_bounds lStar_mem).1]
    linarith only [log_distance ha' hu,hi]
  have he : log (e.Mg ρ)-log muStar =
      slack lStar (e.Mg ρ) (alpha e) + lStar*(log (alpha e)-log AStar) := by
    rw [muStar,log_mass,show log AStar = -G lStar (1/4) from log_lapse,slack]
    ring
  have hl : 0 ≤ lStar := by linarith [lStar_mem.1]
  have ho : |log (e.Mg ρ)-log muStar| ≤ s^4 := by
    rw [he,abs_le]
    constructor <;> linarith only [hh,hg,h₁,ht,h₈,sq_nonneg (alpha e-AStar),
      mul_le_mul_of_nonneg_left (abs_le.mp hj).1 hl,mul_le_mul_of_nonneg_left (abs_le.mp hj).2 hl,
      mul_le_mul_of_nonneg_right lStar_mem.2 (by positivity : 0 ≤ s^4),show 0 ≤ s^4 by positivity]
  refine ⟨hs,hρ,mass_of_log hρ (by linarith [(abs_le.mp ho).2]),?_,hj.trans (half_le_self (by positivity)),ho⟩
  linarith only [hh,hg,ht,sq_nonneg (alpha e-AStar),show 0 ≤ s^8 by positivity]

end HawkingRadiation.Stability
