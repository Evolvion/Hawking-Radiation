import HawkingRadiation.ProfileCertEnds

/-! # Assembling consecutive panels

The logistic errors propagate from the centre out, the lapse invariant
from right to left, and the metric from left to right. Adjacent polynomials
agree exactly in all four dependent variables at their shared knot. -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

inductive Chain : State → List Panel → State → Prop
  | nil (s : State) : Chain s [] s
  | cons {t : State} {ps : List Panel} (p : Panel) (tail : Chain p.last ps t) :
      Chain p.first (p::ps) t

/-- All links are checked by integer equality. -/
def links (s t : State) : List Panel → Bool
  | [] => decide (s=t)
  | p::ps => decide (s=p.first) && links p.last t ps

variable {u : Params} {e : Data} {b : Box} {p : Panel} {s m t : State} {f : Ends}
  {ps qs : List Panel}

theorem links_sound (h : links s t ps = true) : Chain s ps t := by
  induction ps generalizing s with
  | nil =>
    simp [links] at h
    exact h ▸ Chain.nil s
  | cons p ps ih =>
    simp only [links,Bool.and_eq_true,decide_eq_true_eq] at h
    rw [h.1]
    exact .cons p (ih h.2)

namespace Chain

theorem append (hp : Chain s ps m) (hq : Chain m qs t) : Chain s (ps++qs) t := by
  induction hp with
  | nil => exact hq
  | cons p _ ih => exact .cons p (ih hq)

theorem forward {I : Point → Prop} {C D : Panel → Prop} (hp : Chain s ps t)
    (hc : ∀ p ∈ ps, C p) (hs : I s.real)
    (step : ∀ p, C p → I (p.real.atPoint 0) → I (p.real.atPoint 1) ∧ D p) :
    I t.real ∧ ∀ p ∈ ps, D p := by
  induction hp with
  | nil => exact ⟨hs,by simp⟩
  | cons p _ ih =>
    rw [List.forall_mem_cons] at hc ⊢
    rw [← Panel.first_eq] at hs
    obtain ⟨hi,hd⟩ := step p hc.1 hs
    rw [Panel.last_eq] at hi
    obtain ⟨hv,hw⟩ := ih hc.2 hi
    exact ⟨hv,hd,hw⟩

theorem backward {I : Point → Prop} {C D : Panel → Prop} (hp : Chain s ps t)
    (hc : ∀ p ∈ ps, C p) (ht : I t.real)
    (step : ∀ p, C p → I (p.real.atPoint 1) → I (p.real.atPoint 0) ∧ D p) :
    I s.real ∧ ∀ p ∈ ps, D p := by
  induction hp with
  | nil => exact ⟨ht,by simp⟩
  | cons p _ ih =>
    rw [List.forall_mem_cons] at hc ⊢
    obtain ⟨hi,hj⟩ := ih hc.2 ht
    rw [← Panel.last_eq] at hi
    obtain ⟨hv,hw⟩ := step p hc.1 hi
    rw [Panel.first_eq] at hv
    exact ⟨hv,hw,hj⟩

theorem nil_eq (hp : Chain s [] t) : s = t := by
  cases hp
  rfl

theorem cover {x : ℝ} (hp : Chain s ps t) (hx : x ∈ Icc s.real.x t.real.x)
    (hn : ps ≠ []) (hh : ∀ p ∈ ps, 0 < p.real.h) :
    ∃ p ∈ ps, ∃ y ∈ Icc (0:ℝ) 1, p.real.x y = x := by
  induction hp with
  | nil => contradiction
  | @cons t ps p hp ih =>
    rw [List.forall_mem_cons] at hh
    rw [← Panel.first_eq] at hx
    change x ∈ Icc (p.real.x 0) t.real.x at hx
    rw [p.real.endpoints.1] at hx
    rcases le_or_gt x p.last.real.x with hu|hu
    · rw [← Panel.last_eq] at hu
      change x ≤ p.real.x 1 at hu
      rw [p.real.endpoints.2] at hu
      refine ⟨p,List.mem_cons_self, (x-p.real.l)/p.real.h,⟨div_nonneg
        (sub_nonneg.mpr hx.1) hh.1.le, (div_le_one hh.1).mpr (by linarith)⟩,?_⟩
      rw [Trial.x,mul_div_cancel₀ _ hh.1.ne',add_sub_cancel]
    have hne : ps ≠ [] := by
      intro hz
      subst ps
      rw [hp.nil_eq] at hu
      exact hu.not_ge hx.2
    obtain ⟨q,hq,y,hy,he⟩ := ih ⟨hu.le,hx.2⟩ hne hh.2
    exact ⟨q,List.mem_cons_of_mem _ hq,y,hy,he⟩

end Chain


structure Panel.Checked (b : Box) (p : Panel) : Prop where
  test : ∃ z, p.check b z = true
  size : p.T.length ≤ 95

structure Panel.Amplitude (b : Box) (e : Data) (p : Panel) : Prop extends Panel.Checked b p where
  goodA : ∀ y ∈ Icc (0:ℝ) 1, (p.real.atPoint y).GoodA b.real e

structure Panel.Ready (b : Box) (e : Data) (p : Panel) : Prop extends Panel.Amplitude b e p where
  goodG : ∀ y ∈ Icc (0:ℝ) 1, (p.real.atPoint y).GoodG b.real e
  optical : ∀ y ∈ Icc (0:ℝ) 1,
    |p.real.T y-b.real.d / e.model.g (b.real.r (p.real.x y))| ≤ ε

theorem Panel.Checked.local_spec (h : Panel.Checked b p) : ∃ z, p.real.Local b.real z :=
  h.test.imp (fun _ => Panel.check_spec)

theorem Panel.Checked.width (h : Panel.Checked b p) : 0 < p.real.h := by
  obtain ⟨_,hc⟩ := h.local_spec
  exact hc.width

def Panel.goodχ (p : Panel) := ∀ y ∈ Icc (0:ℝ) 1, (p.real.atPoint y).Goodχ

def run (b : Box) (z : Bool) (ps : List Panel) : Bool :=
  ps.all (fun p => p.check b z && decide (p.T.length ≤ 95))

theorem run_spec {z : Bool} (hr : run b z ps = true) :
    ∀ p ∈ ps, Panel.Checked b p ∧ p.real.Local b.real z := by
  simp only [run,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at hr
  intro p hp
  obtain ⟨ht,hn⟩ := hr p hp
  exact ⟨⟨⟨z,ht⟩,hn⟩,Panel.check_spec ht⟩

theorem certify_cutoff (hl : Chain s ps m) (hr : Chain m qs t) (hx : m.real.x = 0)
    (hc : m.real.P = 1/2) (ha : run b false ps = true) (hb : run b true qs = true) :
    ∀ p ∈ ps++qs, Panel.Checked b p ∧ p.goodχ := by
  have hn := hl.backward (I := fun w => w.costχ false ≤ δ^2)
    (D := fun p => Panel.Checked b p ∧ p.goodχ)
    (run_spec ha) (Point.costχ_center hx hc false).le (by
      intro p hp hh
      refine ⟨hp.2.costχ_left hh (left_mem_Icc.mpr zero_le_one),hp.1,fun y hy => ?_⟩
      exact Point.goodχ_of_cost (hp.2.xmem hy) (hp.2.costχ_left hh hy))
  have hp := hr.forward (I := fun w => w.costχ true ≤ δ^2)
    (D := fun p => Panel.Checked b p ∧ p.goodχ)
    (run_spec hb) (Point.costχ_center hx hc true).le (by
      intro p hp hh
      refine ⟨hp.2.costχ_right hh (right_mem_Icc.mpr zero_le_one),hp.1,fun y hy => ?_⟩
      exact Point.goodχ_of_cost (hp.2.xmem hy) (hp.2.costχ_right hh hy))
  intro p h
  exact (List.mem_append.mp h).elim (hn.2 p) (hp.2 p)

theorem certify_lapse (h : Setup b.real e) (l : Chain s ps t)
    (hc : ∀ p ∈ ps, Panel.Checked b p ∧ p.goodχ) (hf : Final b.real t.real f) :
    s.real.Amplitude b.real ∧ ∀ p ∈ ps, Panel.Amplitude b e p := by
  refine l.backward (I := fun w => w.Amplitude b.real)
    hc (Point.amp_end hf.coord hf.amp hf.cut) ?_
  intro p hp hh
  obtain ⟨z,hz⟩ := hp.1.local_spec
  exact ⟨hz.backward h hh (left_mem_Icc.mpr zero_le_one),hp.1,fun _ => hz.goodA h hp.2 hh⟩

theorem certify_metric (h : Setup b.real e) (l : Chain s ps t)
    (ha : ∀ p ∈ ps, Panel.Amplitude b e p) (hi : Initial b.real s.real f)
    (hs : s.real.GoodA b.real e) :
    t.real.costG b.real e ≤ 3*budget^2 ∧ ∀ p ∈ ps, Panel.Ready b e p := by
  refine l.forward (I := fun w => w.costG b.real e ≤ 3*budget^2) ha (hi.bootstrap h hs) ?_
  intro p hp hh
  obtain ⟨z,hz⟩ := hp.toChecked.local_spec
  have hG (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : (p.real.atPoint y).GoodG b.real e :=
    Point.goodG_of_cost (hz.xmem hy).2 (hz.forward h hp.goodA hh hy)
  exact ⟨hz.forward h hp.goodA hh (right_mem_Icc.mpr zero_le_one),hp,hG,
    fun y hy => hz.optical_rate h hy (hp.goodA y hy) (hG y hy)⟩

end HawkingRadiation.ProfileCert
