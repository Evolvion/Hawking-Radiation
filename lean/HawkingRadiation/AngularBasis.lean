import HawkingRadiation.AngularLocal

/-! # A global angular Cauchy basis and its frequency dependence -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

variable {e : Exterior} {a b Λ w r : ℝ} {S : Set ℝ}

private def lo (r : ℝ) := (1+min 2 r)/2
private def hi (r : ℝ) := max 2 r+1
private abbrev window (r : ℝ) := Ioo (lo r) (hi r)

private lemma above (hr : 1 < r) : 1 < lo r := by
  unfold lo
  linarith [lt_min (by norm_num : (1:ℝ) < 2) hr]

private lemma inside (hr : 1 < r) : r ∈ window r := by
  unfold window lo hi
  constructor <;> linarith [min_le_right 2 r,le_max_right 2 r]

private lemma anchor (r : ℝ) : (2:ℝ) ∈ window r := by
  unfold window lo hi
  constructor <;> linarith [min_le_left 2 r,le_max_left 2 r]

theorem initial_mode (e : Exterior) (Λ w u v : ℝ) :
    ∃ X : Mode e Λ w, X.u 2 = u ∧ X.q 2 = v := by
  have hh (r : ℝ) (hr : 1 < r) :
      ∃ X : Local e Λ w (window r), X.u 2 = u ∧ X.q 2 = v := by
    obtain ⟨f,hf,_⟩ := anchor_family e Λ (above hr) (anchor r) (ContinuousMap.const Unit w) u v
    exact ⟨f (),hf ()⟩
  choose X hX using hh
  let U (r : ℝ) := if h : 1 < r then (X r h).u r else 0
  let Q (r : ℝ) := if h : 1 < r then (X r h).q r else 0
  have he (r : ℝ) (hr : 1 < r) (s : ℝ) (hs : s ∈ window r) :
      U s = (X r hr).u s ∧ Q s = (X r hr).q s := by
    have hs' := (above hr).trans hs.1
    let T := window s ∩ window r
    have hu := ((X s hs').restrict (show T ⊆ window s from inter_subset_left)).unique
      ((X r hr).restrict (show T ⊆ window r from inter_subset_right))
      ((convex_Ioo _ _).inter (convex_Ioo _ _))
      ⟨anchor s,anchor r⟩ (show s ∈ T from ⟨inside hs',hs⟩)
      ((hX s hs').1.trans (hX r hr).1.symm) ((hX s hs').2.trans (hX r hr).2.symm)
      (above hr) (anchor r) inter_subset_right
    simp only [U,Q,dite_eq_left hs']
    exact hu
  have hd (r : ℝ) (hr : 1 < r) : HasDerivAt U (Q r/(r^2*e.g r)) r := by
    rw [(he r hr r (inside hr)).2]
    refine ((X r hr).du r (inside hr)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (inside hr)] with s hs
    exact (he r hr s hs).1
  have hd' (r : ℝ) (hr : 1 < r) :
      HasDerivAt Q ((e.A r*Λ-w^2*r^2/e.g r)*U r) r := by
    rw [(he r hr r (inside hr)).1]
    refine ((X r hr).dq r (inside hr)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds (inside hr)] with s hs
    exact (he r hr s hs).2
  refine ⟨⟨U,Q,hd,hd'⟩,?_⟩
  have hx : (1:ℝ) < 2 := by norm_num
  simp only [U,Q,dite_eq_left hx]
  exact hX 2 hx

def basis (e : Exterior) (Λ u v w : ℝ) := (initial_mode e Λ w u v).choose

theorem basis_start (e : Exterior) (Λ u v w : ℝ) :
    (basis e Λ u v w).u 2 = u ∧ (basis e Λ u v w).q 2 = v :=
  (initial_mode e Λ w u v).choose_spec

theorem basis_continuous (e : Exterior) (Λ u v : ℝ) (hr : 1 < r) :
    Continuous (fun w => (basis e Λ u v w).u r) ∧
    Continuous (fun w => (basis e Λ u v w).q r) := by
  suffices hh : ∀ w, ContinuousAt (fun z => (basis e Λ u v z).u r) w ∧
      ContinuousAt (fun z => (basis e Λ u v z).q r) w from
    ⟨continuous_iff_continuousAt.mpr fun w => (hh w).1,
      continuous_iff_continuousAt.mpr fun w => (hh w).2⟩
  intro w
  let K := Icc (w-1) (w+1)
  let k : C(K,ℝ) := ⟨Subtype.val,continuous_subtype_val⟩
  obtain ⟨f,hf,cf⟩ := anchor_family e Λ (above hr) (anchor r) k u v
  have he (s : K) :
      (basis e Λ u v s).u r = (f s).u r ∧ (basis e Λ u v s).q r = (f s).q r := by
    let X := basis e Λ u v s
    let Y : Local e Λ (k s) (window r) :=
      ⟨X.u,X.q,fun t ht => X.du t ((above hr).trans ht.1),
        fun t ht => X.dq t ((above hr).trans ht.1)⟩
    have hz := basis_start e Λ u v s
    exact Y.unique (f s) (convex_Ioo _ _) (anchor r) (inside hr)
      (hz.1.trans (hf s).1.symm) (hz.2.trans (hf s).2.symm) (above hr) (anchor r) Subset.rfl
  have hw : K ∈ 𝓝 w := Icc_mem_nhds (by linarith) (by linarith)
  constructor
  · apply ContinuousOn.continuousAt (s := K) _ hw
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cf r).1.congr fun s => (he s).1.symm
  · apply ContinuousOn.continuousAt (s := K) _ hw
    rw [continuousOn_iff_continuous_domRestrict]
    exact (cf r).2.congr fun s => (he s).2.symm

end HawkingRadiation.Angular
