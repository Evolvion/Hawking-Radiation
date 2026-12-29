import HawkingRadiation.PackEnergy
import HawkingRadiation.WaveCertPanel
import HawkingRadiation.SignStep

/-! # Soundness of individual inward and outward packed steps -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set WaveCert

/-- All tests on a solution curve and its outgoing value. -/
def panel (n : ℕ) (r : Rate) (s : State) (rows : List State) (v : Path := Path.zero) : Bool :=
  let p := path n rows
  decide (rows.length ≤ 128) && p.ok && p.first == s && p.last.stored n && p.check n r v

def result (n : ℕ) (rows : List State) := (path n rows).last

variable {n : ℕ} {x : ℝ} {a : Vec} {s : State} {r : Rate} {rows : List State} {v : Path}

set_option maxHeartbeats 1500000

theorem panel_rep (h : panel n r s rows v) :
    ∃ P, (path n rows).Rep n P ∧ (path n rows).first = s ∧
      (result n rows).stored n ∧ (path n rows).check n r v := by
  simp only [panel,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  obtain ⟨p,hp⟩ := path_rep h.1.1.1.1 h.1.1.1.2
  exact ⟨p,hp,h.1.1.2,h.1.2,h.2⟩

theorem panel_ok {g : ℝ → ℝ} {t k R h : ℝ} (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hi : 1 < R) (hf : 1 < R+h)
    (hr : r.Valid n x (fun y => h*(t*k)/g (t*(R+h*y))) (fun y => 2*|h|/(R+h*y)) 0)
    (hs : s.Valid n x a) (ha : N a ≤ 100000) (hc : panel n r s rows) :
    ∃ b, (result n rows).Valid n x b ∧ Panel g t k R h a b stepError := by
  obtain ⟨P,hp,he,hl,hh⟩ := panel_rep hc
  clear hc
  unfold result at hl ⊢
  generalize path n rows = p at hp he hl hh ⊢
  subst s
  have heq := (hp.atFirst x).unique hs
  refine ⟨_,hp.atLast hl x,hi,hf,P.val x,heq,rfl,(P.cont x).continuousOn,?_⟩
  have hd : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ 2*|h|/(R+h*y) := by
    intro y hy
    have hu : 0 < R+h*y := by
      rcases le_total 0 h with ht|ht
      · linarith only [hi,mul_nonneg ht hy.1.le]
      linarith only [hf,mul_le_mul_of_nonpos_left hy.2.le ht]
    positivity
  intro y hy
  rw [← heq] at ha
  have hres := hp.simple hn hr hh hx hd ha hy
  exact hres

section
open Response.Endpoint

def dualPanel (n : ℕ) (r : Rate) (s t : State) (rows ts : List State) :=
  panel n r.basic s rows && panel n r t ts (path n rows)

theorem dual_ok {t : State} {b : Vec} {k R h : ℝ} {ts : List State}
    (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hi : h < 0) (hf : Response.Endpoint.radius ≤ R+h)
    (hr : r.Valid n x (fun y => h*rate k (R+h*y)) (fun y => -2*h/(R+h*y))
      (fun y => h*coupling k (R+h*y)))
    (hs : s.Valid n x a) (ha : N a ≤ 100000)
    (ht : t.Valid n x b) (hb : N b ≤ 100000)
    (hσ : ∀ y ∈ Ioo (0:ℝ) 1, |h*coupling k (R+h*y)| ≤ 10)
    (hc : dualPanel n r s t rows ts) :
    ∃ C T, Step k R h C T stepError ∧ C 0 = a ∧ T 0 = b ∧
      (result n rows).Valid n x (C 1) ∧ (result n ts).Valid n x (T 1) := by
  rw [dualPanel,Bool.and_eq_true] at hc
  obtain ⟨P,hp,ep,lp,hh⟩ := panel_rep hc.1
  obtain ⟨V,hv,ev,lv,hv'⟩ := panel_rep hc.2
  clear hc
  unfold result at lp lv ⊢
  generalize path n rows = p at hp ep lp hh hv' ⊢
  generalize path n ts = v at hv ev lv hv' ⊢
  subst s
  subst t
  have heq := (hp.atFirst x).unique hs
  have heq' := (hv.atFirst x).unique ht
  rw [← heq] at ha
  rw [← heq'] at hb
  have hd : ∀ y ∈ Ioo (0:ℝ) 1, 0 ≤ -2*h/(R+h*y) := by
    intro y hy
    apply div_nonneg (by linarith only [hi])
    linarith only [radius_gt,hf,mul_le_mul_of_nonpos_left hy.2.le hi.le]
  have hs' (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : N (P.val x z) ≤ 100001 := by
    have h₀ : ∀ y ∈ Ioo (0:ℝ) 1, N (Field.zero.val x y) ≤ 0 := by simp
    have hl := path_bound hn hp (Path.zero_rep n) hr.basic hh hx hd h₀
      (L := 0) (by simp) (by norm_num) (Ioo_subset_Icc_self hz)
    linarith only [ha,hl]
  refine ⟨P.val x,V.val x,⟨hi,hf,(P.cont x).continuousOn,(V.cont x).continuousOn,ha,hb,
    hσ,?_,?_⟩,heq,heq',hp.atLast lp x,hv.atLast lv x⟩
  · intro y hy
    have hres := hp.simple hn hr.basic hh hx hd ha hy
    exact hres
  intro y hy
  have hres := hv.sound hn hp hr hv' hx hd hb hs' hσ hy
  exact hres

end

end HawkingRadiation.Pack
