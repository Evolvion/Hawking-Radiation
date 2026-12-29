import HawkingRadiation.TransitionRadial
import HawkingRadiation.HotPhysicalExterior

/-! # Frequency families for the radial response -/

open Filter Set MeasureTheory
open scoped Topology
noncomputable section
namespace HawkingRadiation.Response

open Transfer HawkingRadiation.Uniform

variable {g h : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)} {Y : Solution h k (Ioi t)}

/-- Free phases may be chosen independently at each frequency. -/
structure Modes (g : ℝ → ℝ) (t : ℝ) where
  start : 0 < t
  speed : Speed g t
  outer : (k : ℝ) → Solution g k (Ioi t)
  inner : (k : ℝ) → Solution g k (Ioi t)
  out : ∀ {k}, 0 < k → Outgoing (outer k)
  inc : ∀ {k}, 0 < k → Incoming (inner k)

namespace Modes

def select (hg : Speed g t) (ht : 0 < t) : Modes g t where
  start := ht
  speed := hg
  inner k := (exists_incoming hg ht k).choose
  outer k := if hk : 0 < k then (exists_outgoing hg hk).choose else (exists_incoming hg ht k).choose
  inc {_} _ := (exists_incoming hg ht _).choose_spec
  out {_} hk := by
    rw [dite_eq_left hk]
    exact (exists_outgoing hg hk).choose_spec

variable (M : Modes g t) (N : Modes h t)

def p (k r : ℝ) := outerRatio (M.outer k) r
def q (k r : ℝ) := innerRatio (M.inner k) r

def atCut (k r : ℝ) := response (M.outer k) (N.inner k) r

theorem atCut_eq (k r : ℝ) : M.atCut N k r = kernel k t (M.p k r) (N.q k r) := rfl

theorem atCut_bound (hk : 0 < k) (hr : t < r) : |M.atCut N k r| ≤ budget t k / Real.sqrt r :=
  response_bound M.speed (M.out hk) (N.inc hk) M.start hk hr

end Modes

variable {l : ℝ}

def det (P : Solution g k (Ioi t)) (Y : Solution g l (Ioi t)) (r : ℝ) :=
  rightWave P r * leftWave Y r - rightWave Y r * leftWave P r

def detRate (P : Solution g k (Ioi t)) (Y : Solution g l (Ioi t)) (r : ℝ) :=
  Complex.I * ((k-l:ℝ):ℂ) * ((1/g r:ℝ):ℂ) *
    (rightWave P r*leftWave Y r + rightWave Y r*leftWave P r)

theorem det_deriv (P : Solution g k (Ioi t)) (Y : Solution g l (Ioi t))
    (ht : 0 < t) (hr : t < r) : HasDerivAt (det P Y) (detRate P Y r) r := by
  refine (((rightWave_deriv P ht.le hr).fun_mul (leftWave_deriv Y ht.le hr)).fun_sub
    ((rightWave_deriv Y ht.le hr).fun_mul (leftWave_deriv P ht.le hr))).congr_deriv ?_
  unfold detRate
  push_cast
  ring

def BoundedAt (P : Solution g k (Ioi t)) (x B : ℝ) :=
  ‖leftWave P x‖ ≤ B ∧ ‖rightWave P x‖ ≤ B

theorem det_change {a B : ℝ} (hg : Speed g t) (ht : 0 < t) (ha : t < a) (hr : t < r)
    (hb : 0 ≤ B) :
    ∃ C : ℝ, ∀ {u v : ℝ} (P : Solution g u (Ioi t)) (Y : Solution g v (Ioi t)),
      (∀ x ∈ uIcc a r, BoundedAt P x B) → (∀ x ∈ uIcc a r, BoundedAt Y x B) →
      ‖det P Y r - det P Y a‖ ≤ |u-v| *C := by
  have hx {x : ℝ} (h : x ∈ uIcc a r) : t < x := (lt_min ha hr).trans_le h.1
  have hc : ContinuousOn (fun x => 1/g x) (uIcc a r) := fun x h =>
    (continuousAt_const.div (hg.diff (hx h)).continuousAt (hg.pos (hx h)).ne').continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  refine ⟨K*(B*B+B*B)*‖r-a‖,?_⟩
  intro u v P Y hu hv
  have hp : 0 ≤ K := (norm_nonneg _).trans (hK a left_mem_uIcc)
  have hd : ∀ x ∈ uIcc a r, HasDerivWithinAt (det P Y) (detRate P Y x) (uIcc a r) x :=
    fun x h => (det_deriv P Y ht (hx h)).hasDerivWithinAt
  have he (x : ℝ) (h : x ∈ uIcc a r) : ‖detRate P Y x‖ ≤ |u-v| *K*(B*B+B*B) := by
    rw [detRate,norm_mul,norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,
      Real.norm_eq_abs,Complex.norm_real]
    obtain ⟨hl,hr'⟩ := hu x h
    obtain ⟨hl',hr''⟩ := hv x h
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hK x h) (abs_nonneg _)) ?_
      (norm_nonneg _) (by positivity)
    apply (norm_add_le ..).trans
    rw [norm_mul,norm_mul]
    exact add_le_add (mul_le_mul hr' hl' (norm_nonneg _) hb)
      (mul_le_mul hr'' hl (norm_nonneg _) hb)
  simpa only [mul_assoc] using (convex_Icc (min a r) (max a r)).norm_image_sub_le_of_norm_hasDerivWithin_le
    hd he (left_mem_uIcc (a:=a) (b:=r)) right_mem_uIcc

end HawkingRadiation.Response
