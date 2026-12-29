import HawkingRadiation.MomentTail

/-! # Optical anchors with a common starting time -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Moment
open Density HawkingRadiation.Inner

variable {e f : Exterior} {t u s A m B a ρ π₀ : ℝ} {r R : ℝ → ℝ}

theorem anchor (h : Core f t u R) (hf : RN f)
    (ha : 0 < A) (ha' : A ≤ alpha f) (hb : 1 ≤ B)
    (ht : t ≤ u) (hu : u ≤ B*t) :
    Anchor f t u A (1/(2*B)) B R := by
  have hp := zero_lt_one.trans_le hb
  refine ⟨h,hf,ha,ha',hb,ht,hu,⟨by positivity,by field_simp; linarith⟩,?_⟩
  apply le_trans _ (hf.start h.scale).1
  field_simp
  linarith only [hu]

def upper (A a : ℝ) := 2+4/(A*a)

theorem upper_large (ha : 0 < A) (hb : 0 < a) : 2 ≤ upper A a :=
  le_add_of_nonneg_right (by positivity)

theorem initial (h : Core e t u r) (ha : 0 < A) (ha' : A ≤ alpha e)
    (hb : 0 < a) (hg : a ≤ e.g (101/100)) :
    y e (101/100) ≤ upper A a*t := by
  have ht := h.pos
  have hx : (101:ℝ)/100 ∈ Ioc (1:ℝ) (101/100) := by constructor <;> norm_num
  have hl := length_lower (e:=e) hx ha' hg ha hb
  have hp := (show 0 < A*a/2 by positivity).trans_le hl
  have hm := tau_lt_L e hx.1
  have hτ := e.temperature.1
  have he := log_le_sub_one_of_pos
    (div_pos (by linarith : 0 < L e (101/100)+e.τ) hp)
  have hh : (L e (101/100)+e.τ)/(L e (101/100)-e.τ)-1 =
      2*e.τ/(L e (101/100)-e.τ) := by field_simp; ring
  rw [hh] at he
  have hi := he.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hl)
  rw [y,div_le_iff₀ (by positivity)]
  refine hi.trans ?_
  rw [h.scale,upper]
  field_simp
  linarith only [show 0 ≤ A*a by positivity]

theorem start_cap (ht : 0 < t) (ha : 0 < a) (hρ : 60 ≤ ρ) (hf : Floor ρ a e) :
    startTime ρ π₀ t e ≤ (|π₀|+ρ/a)*t := by
  rw [startTime,mul_comm]
  exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
    (harmonic_bound π₀ ha hf (left_mem_Icc.mpr (by linarith)))) ht.le

theorem radial_nonneg (ρ t : ℝ) (p : ℝ → ℝ) : 0 ≤ radial ρ t p := by
  apply setIntegral_nonneg measurableSet_Ioc
  intro x hx
  have hp := (phase_kernel.bound (t*p x)).1
  have hu : 0 < x := by linarith [hx.1]
  positivity

theorem radial_upper {p : ℝ → ℝ} (ht : 0 < t) (hρ : 60 ≤ ρ)
    (hh : ∀ x ∈ Icc (101/100) ρ, |p x| ≤ B) :
    radial ρ t p ≤ 2*kernelBound*B^2*ρ^4*t^2 := by
  have hp : 0 < ρ := by linarith
  have hk := kernelBound_pos
  have hK : 0 ≤ 2*kernelBound*B^2*ρ^4*t^2 := by positivity
  let f (x : ℝ) := 2*phaseMean (t*p x)*x^3
  change (∫ x in Ioc (101/100) ρ, f x) ≤ _
  by_cases hi : IntegrableOn f (Ioc (101/100) ρ)
  · let K := 2*kernelBound*(t*B)^2*ρ^3
    have hu : 0 ≤ K := by unfold K; positivity
    have he : (∫ x in Ioc (101/100) ρ, f x) ≤ ∫ _x in Ioc (101/100) ρ, K := by
      apply setIntegral_mono_on hi (integrableOn_const measure_Ioc_lt_top.ne) measurableSet_Ioc
      intro x hx
      have hx' : 0 < x := by linarith [hx.1]
      have hv : phaseMean (t*p x) ≤ kernelBound*(t*B)^2 := by
        refine (phase_kernel.bound _).2.trans (mul_le_mul_of_nonneg_left
          ((min_le_right _ _).trans ?_) hk.le)
        rw [mul_pow,mul_pow,← sq_abs (p x)]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) (hh _ (Ioc_subset_Icc_self hx)) 2) (sq_nonneg _)
      unfold f K
      rw [mul_assoc (2:ℝ) kernelBound]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num))
        (pow_le_pow_left₀ hx'.le hx.2 3) (by positivity) (by positivity)
    rw [setIntegral_const,Real.volume_real_Ioc_of_le (by linarith),smul_eq_mul] at he
    exact he.trans ((mul_le_mul_of_nonneg_right (sub_le_self ρ
      (by norm_num : (0:ℝ) ≤ 101/100)) hu).trans_eq (by unfold K; ring))
  rw [integral_undef hi]
  exact hK

end HawkingRadiation.Moment
