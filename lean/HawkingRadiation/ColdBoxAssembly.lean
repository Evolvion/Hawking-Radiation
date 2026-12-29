import HawkingRadiation.ColdBoxFloors
import HawkingRadiation.ColdBoxGlobal
import HawkingRadiation.ColdWallChecker
import HawkingRadiation.WallWeight

/-! # Closed coverage of the wall radii
A box is delimited by a wall bracket [l,A] and the first outer
slowdown bracket [b,B]. A zero upper endpoint denotes the case
where no further slowdown is required.
-/
open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox
open Transfer ColdWall
open ColdWall.Checker (Slab Bin)

def tests (l A b B : ℕ) : List Test :=
  (l,A,650000)::(if B = 0 then [] else [(b,B,900000)])

def Broad (g : ℝ → ℝ) (b : ℕ) : Prop :=
  ∀ r ∈ Icc 0.15 (read b), 0.10 ≤ g r

inductive Levels (ds : List Test) (b : ℕ) : ℕ → List Slab → Prop
  | nil {r} : Levels ds b r []
  | bare {r R h v xs} (hr : r ≤ R)
      (hb : (h ≤ 350000 ∧ R ≤ 150000) ∨ (h ≤ 100000 ∧ R ≤ b))
      (hs : Levels ds b R xs) : Levels ds b r ((R,h,v)::xs)
  | extra {r R h v xs} (hr : r ≤ R)
      (hu : h ≤ scale) (hf : above ds r R (scale-h))
      (hs : Levels ds b R xs) : Levels ds b r ((R,h,v)::xs)

variable {e : Exterior} {a : ℝ} {ds : List Test} {xs : List Slab}
    {l A b B r R v : ℕ}

private theorem bare_speed (g : ℝ → ℝ) {t : ℝ} (hw : Wall g t a) (hb : Broad g b)
    {h : ℕ} (hm : (h ≤ 350000 ∧ R ≤ 150000) ∨ (h ≤ 100000 ∧ R ≤ b))
    (y : ℝ) (hy : y ∈ Icc a (read R)) : read h ≤ g y := by
  rcases hm with hm|hm
  · have hh := hy.2.trans ((read_mono hm.2).trans (by norm_num [read,scale] :
        read 150000 ≤ 0.15))
    exact (read_mono hm.1).trans ((by norm_num [read,scale] : read 350000 ≤ 0.35).trans
      (hw.floor y ⟨hy.1,hh⟩))
  refine (read_mono hm.1).trans ((by norm_num [read,scale] : read 100000 ≤ 0.10).trans ?_)
  rcases le_total y 0.15 with hh|hh
  · exact (by norm_num : (0.10:ℝ) ≤ 0.35).trans (hw.floor y ⟨hy.1,hh⟩)
  exact hb y ⟨hh,hy.2.trans (read_mono hm.2)⟩

private theorem Levels.steps (he : Quiet e) (hw : Wall (speed e) (horizonScale e) a)
    (hb : Broad (speed e) b) (hd : hits (speed e) (horizonScale e) ds)
    (hs : Levels ds b r xs) (ha : a ≤ read r) : Steps (speed e) (read r) xs := by
  induction hs with
  | nil => trivial
  | bare hr hu _ ih =>
    exact ⟨read_mono hr,fun y hy => bare_speed _ hw hb hu y ⟨ha.trans hy.1,hy.2⟩,
      ih (ha.trans (read_mono hr))⟩
  | @extra r R h v xs hr hu hf _ ih =>
    refine ⟨read_mono hr,?_,ih (ha.trans (read_mono hr))⟩
    intro y hy
    have hh := hf e he hd y hy
    rw [read,Nat.cast_sub hu,sub_div,div_self unit_pos.ne',sub_sub_cancel] at hh
    exact hh.le

def Enough (e : Exterior) (a : ℝ) : Prop :=
  ∃ c₀ c₂ K cost : ℝ, 0 ≤ c₀ ∧ 0 ≤ c₂ ∧
    Low (speed e) (horizonScale e) a c₀ K cost ∧
    (∀ k ∈ Icc K 26, Mid (speed e) (horizonScale e) a c₀ c₂ k) ∧
    1+0.69*a ≤ discounted (wallSpectrum e (horizonScale e) a) a c₀ c₂ - a*(cost+0.0015)

def Block (l A b B : ℕ) : Prop :=
  ∀ e : Exterior, ∀ a : ℝ, Quiet e → Wall (speed e) (horizonScale e) a →
    a ∈ Icc (read l) (read A) → Broad (speed e) b →
    hits (speed e) (horizonScale e) (tests l A b B) → Enough e a

theorem block {K cost c₀ c₂ : ℕ} {bins : List Bin}
    (hu : A ≤ 42000) (hr : A ≤ R) (hr' : R ≤ 150000)
    (hf : Levels (tests l A b B) b R xs)
    (hv : verified ((R,350000,v)::xs) = true)
    (hc : Checker.check l A c₀ c₂ K cost ((R,350000,v)::xs) bins = true)
    (hα : read c₂*(read A)^2 ≤ 0.005)
    (hs : 0.69 + read cost + 0.0015 ≤ score (read A) (read c₀) (read c₂)) : Block l A b B := by
  intro e a he hw ha hb hd
  have ht := horizonScale_pos e
  have hp := ht.trans hw.start
  have h₁ := ha.2.trans (read_mono hr)
  have hh : Steps (speed e) a ((R,350000,v)::xs) :=
    ⟨h₁,bare_speed _ hw hb (.inl ⟨le_rfl,hr'⟩),hf.steps he hw hb hd h₁⟩
  have hl : a ∈ Icc (Checker.val l) (Checker.val A) := by rwa [val_read,val_read]
  have hx := Checker.check_ok ht he.scale hw.start hw.ratio hl (floors ht hw.start hh hv) hc
  simp only [val_read] at hx
  refine ⟨_,_,_,_,read_nn c₀,read_nn c₂,hx.1,hx.2,?_⟩
  have hu' := (read_mono hu).trans (by norm_num [read,scale] : read 42000 ≤ 0.042)
  have hg := wall_gain ht hw.start hw.speed.le ha.2 hu' (read_nn c₀) (read_nn _) hα
  linarith only [mul_le_mul_of_nonneg_right hs hp.le,hg]

theorem Block.impossible (h : excluded (tests l A b B)) : Block l A b B :=
  fun e _ he _ _ _ hd => (h e he hd).elim

theorem Block.split (hB : 0 < B) (h : Block l A b B) (h' : Block l A B 0) :
    Block l A b 0 := by
  intro e a he hw ha hb hd
  by_cases hu : Broad (speed e) B
  · exact h' e a he hw ha hu hd
  unfold Broad at hu
  push Not at hu
  obtain ⟨y,hy,hg⟩ := hu
  have hh : read b ≤ y := by
    by_contra! h
    exact hg.not_ge (hb _ ⟨hy.1,h.le⟩)
  have ht := he.start.trans_le ((by norm_num : (0.0088:ℝ) ≤ 0.15).trans hy.1)
  apply h e a he hw ha hb
  intro d hmem
  simp only [tests,ite_eq_right hB.ne',List.mem_cons,List.not_mem_nil,or_false] at hmem
  rcases hmem with rfl|rfl
  · exact hd _ List.mem_cons_self
  exact ⟨read_nn b,read_nn _,y,⟨hh,hy.2⟩,ht,hg.le.trans (by norm_num [read,scale])⟩

theorem Block.expand (h : above (tests l A b 0) b B 900000)
    (h' : Block l A B 0) : Block l A b 0 := by
  intro e a he hw ha hb hd
  refine h' e a he hw ha ?_ hd
  intro y hy
  rcases le_total y (read b) with hh|hh
  · exact hb _ ⟨hy.1,hh⟩
  have hu := h e he hd y ⟨hh,hy.2⟩
  norm_num [read,scale] at hu
  linarith

def Span (l A : ℕ) : Prop :=
  ∀ e : Exterior, ∀ a : ℝ, Quiet e → Wall (speed e) (horizonScale e) a →
    a ∈ Icc (read l) (read A) → Enough e a

theorem span (h : Block l A 680000 0) : Span l A := by
  intro e a he hw ha
  have hh : Broad (speed e) 680000 := by
    rw [Broad,show read 680000 = 0.68 by norm_num [read,scale]]
    exact he.global.2
  apply h e a he hw ha hh
  intro d hd
  simp only [tests,ite_true,List.mem_singleton] at hd
  subst d
  exact ⟨read_nn l,read_nn _,a,ha,hw.start,hw.speed.trans_le (by norm_num [read,scale])⟩

theorem Span.join {M : ℕ} (h : Span l M) (h' : Span M A) : Span l A := by
  intro e a he hw ha
  rcases le_total a (read M) with hm|hm
  · exact h e a he hw ⟨ha.1,hm⟩
  exact h' e a he hw ⟨hm,ha.2⟩

end HawkingRadiation.Uniform.ColdBox
