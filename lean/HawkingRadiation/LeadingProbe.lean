import HawkingRadiation.LeadingFlat

/-! # Compactly supported positive heat tests

An energy difference removes the divergent constant in the wall
resolvent. A second operation localizes in heat time. Both operations
preserve the order of completely monotone differences.
-/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation

namespace Heat

variable {F G : ℝ → ℝ} {x : ℝ}

theorem CM.difference (h : CM F) (z : Step) : CM (diff z F) :=
  fun l _ hx => h (z::l) _ hx

theorem CM.translate (h : CM F) (z : Step) : CM (fun x => F (x+z.val)) := by
  intro l y hy
  rw [delta_shift]
  exact h l _ (add_pos hy z.property)

theorem CM.plus (hf : CM F) (hg : CM G) : CM (fun x => F x + G x) := by
  intro l y hy
  rw [delta_add]
  exact add_nonneg (hf l _ hy) (hg l _ hy)

theorem CM.decreases (h : CM F) (hx : 0 < x) {y : ℝ} (hxy : x ≤ y) : F y ≤ F x := by
  rcases hxy.eq_or_lt with rfl | hu
  · exact le_rfl
  have he : 0 ≤ F x - F (x+(y-x)) := h [⟨y-x,sub_pos.mpr hu⟩] x hx
  rwa [add_sub_cancel,sub_nonneg] at he

theorem CM.diff_sub (h : CM (fun y => F y-G y)) (z : Step) :
    CM (fun y => diff z F y - diff z G y) := by
  have he : (fun y => diff z F y - diff z G y) = diff z (fun y => F y-G y) := by
    funext y; unfold diff; ring
  exact he.symm ▸ h.difference z

/-- Drop the nonnegative difference of the delay factor before passing
to the limit. Its derivative need not be small relative to 1/d. -/
theorem CM.delay_drop (hf : CM F) (hg : CM G) (z : Step) :
    CM (fun x => diff z (fun y => F y * G y) x - F x * diff z G x) := by
  have he : (fun x => diff z (fun y => F y * G y) x - F x * diff z G x) =
      fun x => diff z F x * G (x+z.val) := by
    funext y; unfold diff; ring
  rw [he]
  exact (hf.difference z).mul (hg.translate z)

end Heat

namespace Leading
open Heat Heat.Slab Heat.Trials

structure Probe where
  l : Step
  h : Step
  z : Step
  x : ℝ
  c : ℝ
  energy : 0 < x
  threshold : 0 < c

namespace Probe

variable (q : Probe) {F G K : ℝ → ℝ}

def clip (v : ℝ) := max (v-q.c) 0
def kernel (u : ℝ) := q.clip (prob q.l q.h u) * exp (-(q.x*u)) * damp q.z u
def apply (K : ℝ → ℝ) := ∫ u in Ioi 0, q.kernel u*K u
def eval (F : ℝ → ℝ) := Trials.test q.l q.h q.clip F q.x
def read (F : ℝ → ℝ) := q.eval (diff q.z F)

theorem clip_cont : Continuous q.clip := by unfold clip; fun_prop
theorem kernel_cont : Continuous q.kernel := by unfold kernel clip prob damp; fun_prop

theorem kernel_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ q.kernel u :=
  mul_nonneg (mul_nonneg (le_max_right _ _) (exp_pos _).le) (damp_mem q.z hu).1.le

theorem eval_mono (hf : CM F) (hg : CM G) (ho : CM (fun u => G u-F u)) :
    q.eval F ≤ q.eval G :=
  test_mono q.l q.h hf hg ho q.energy q.clip_cont.continuousOn (fun _ _ => le_max_right _ _)

theorem read_mono (hf : CM F) (hg : CM G) (ho : CM (fun u => G u-F u)) :
    q.read F ≤ q.read G :=
  q.eval_mono (hf.difference _) (hg.difference _) (ho.diff_sub _)

theorem represented (t : Transform F K) : q.read F = q.apply K := by
  rw [read,eval,(t.drop q.z).evaluated q.l q.h q.energy q.clip_cont]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only [kernel,damp]
  ring

theorem free_eval : q.eval (incrementRoot q.z) = q.apply free := by
  rw [eval,(free_transform q.z).evaluated q.l q.h q.energy q.clip_cont]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u _
  dsimp only [kernel]
  ring

end Probe
end Leading
end HawkingRadiation
