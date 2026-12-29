import HawkingRadiation.WaveCertCoreBuild
import HawkingRadiation.WaveCertStart

/-! # From an accepted horizon certificate to the physical column -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

variable {d : CoreData} {n m : ℕ} {x η a τ β ξ : ℝ}

theorem coreFree_valid (hn₀ : 0 < n) (x : ℝ) :
    coreFree.Valid n x (free (-1)) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [free,coreFree,Complex.one_re] using one_entry hn₀ x
  · exact Entry.zero _ _
  · simpa [free,coreFree] using Entry.zero n x
  · simp [free,coreFree]
    exact ⟨C (-(unit:ℤ)),(Fits.const (by decide +kernel : |-(unit:ℤ)| ≤ (limit:ℤ))).weaken
      hn₀ le_rfl,atInt_C ..,by rw [atReal_C,Int.cast_neg,Int.cast_natCast,neg_div,
        div_self (ne_of_gt unit_pos)]⟩

theorem CoreData.accepted (hn : n ≤ 128) (hx : |x| ≤ 1) (hd : d.Accurate x β ξ η a τ)
    {rows : List State} {s : State} {v : Vec} (hs : s.Valid n x v) (hv : K v = 0)
    {q : Pack.Path} {Q : Pack.Field} (hq : Thin q n Q) (hc : d.accept n rows s q) :
    ∃ P : Pack.Field, Thin (path n rows) n P ∧ P.val x 0 = v ∧
      (∀ y ∈ Ioo (0:ℝ) 1, ∃ e : Vec, N e ≤ 1/10^15 ∧
        HasDerivAt (P.val x) (coreRhs (coreRate β η a τ y) β η y (P.val x y) +
          ξ • J (Q.val x y) + e) y) ∧ (path n rows).last.Valid n x (P.val x 1) := by
  simp only [accept,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hc
  obtain ⟨P,hP⟩ := thin_rep (show rows.length ≤ 128 by omega) hc.1.1.1.2
  have h₀ := hP.path.atFirst x
  rw [hc.1.1.2] at h₀
  have he := h₀.unique hs
  refine ⟨P,hP,he,?_,hP.path.atLast hc.1.2 x⟩
  intro y hy
  have h := hd.residual hc.1.1.1.1.2 hP hq (by rw [he,hv]) hn hx hy hc.2
  exact ⟨_,h,by rw [add_sub_cancel]; exact P.deriv x y⟩

theorem CoreData.primal (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hd : d.Accurate x β ξ η a τ) (hc : d.test n m) :
    ∃ P : Pack.Field, Thin (path n (d.propose n m coreFree)) n P ∧
      CoreTrial β η a τ (P.val x) (1/10^15) ∧ (d.result n m).Valid n x (P.val x 1) := by
  obtain ⟨P,hP,h₀,he,hv⟩ := accepted hn hx hd (coreFree_valid hn₀ x) K_free (Thin.zero _) hc
  refine ⟨P,hP,⟨h₀,(P.cont x).continuousOn,?_⟩,hv⟩
  intro y hy
  obtain ⟨e,he,h⟩ := he y hy
  refine ⟨e,he,?_⟩
  rw [Pack.Field.zero_val,show J 0 = 0 by simp [J],smul_zero,add_zero] at h
  exact h


theorem coreRate_one (w : ℝ) (hη : 0 < η) {y : ℝ} (hy : 0 < y) :
    coreRate w η 1 1 y = w/y + w/η := by
  unfold coreRate
  field_simp
  ring

theorem CoreData.dual_ok (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hd : d.Accurate x β (β/η) η 1 1) (hc : d.dual n m) :
    ∃ V U : ℝ → Vec, CoreTrial β η 1 1 V (1/10^15) ∧ CoreTangent β η V U (1/10^15) ∧
      (d.result n m).Valid n x (V 1) ∧ (d.tangent n m).Valid n x (U 1) := by
  simp only [dual,Bool.and_eq_true] at hc
  obtain ⟨P,hP,hV,hv⟩ := primal hn₀ hn hx hd (show d.test n m from hc.1)
  obtain ⟨Q,_,h₀,he,hu⟩ := accepted hn hx hd (State.zero_valid n x) K_zero hP hc.2
  refine ⟨P.val x,Q.val x,hV,⟨h₀,(Q.cont x).continuousOn,?_⟩,hv,hu⟩
  intro y hy
  rw [← coreRate_one β (zero_lt_one.trans_le hd.hη) hy.1]
  exact he y hy

theorem CoreData.col_close {g : ℝ → ℝ} {k t : ℝ} {Q : Solution g k (Ioi t)}
    (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hd : d.Accurate x (t*k/τ) ξ η a τ)
    (hc : d.test n m) (hi : Incoming Q) (ht : 0 < t) (ha : 0 < a)
    (hg : ∀ v ∈ Ioc (0:ℝ) 1, g (t*(1+v/η)) = coreSpeed η a τ v) :
    ∃ w, (d.result n m).Valid n x w ∧ Close (col Q (1+1/η)) w (1/10^15) := by
  obtain ⟨_,_,hV,hw⟩ := primal hn₀ hn hx hd hc
  refine ⟨_,hw,?_⟩
  simpa only [mul_one] using hV.close hi ht (zero_lt_one.trans_le hd.hη) ha hd.hτ hg
    (show (1:ℝ) ∈ Ioc (0:ℝ) 1 from ⟨zero_lt_one,le_rfl⟩)



theorem incoming_core {g : ℝ → ℝ} {k t : ℝ} {Q : Solution g k (Ioi t)}
    {f : Bin} {H A T : ℚ} (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1)
    (hη : 1 ≤ (H:ℝ)) (hτ : 0 < (T:ℝ)) (htη : 1 ≤ (T:ℝ)*H)
    (ha : 0 < a) (hA : |a-A| ≤ 1/10^30) (hb : |f.freq x/T| ≤ 8)
    (hc : (coreData f H A T).test n m) (hw : t*k = f.freq x)
    (hi : Incoming Q) (ht : 0 < t)
    (hg : ∀ v ∈ Ioc (0:ℝ) 1, g (t*(1+v/(H:ℝ))) = coreSpeed H a T v) :
    ∃ w, ((coreData f H A T).result n m).Valid n x w ∧
      Close (col Q (1+1/(H:ℝ))) w (1/10^15) := by
  have hd := core_accurate (σ := 0) hη hτ htη ha.le hA hb (by norm_num)
  rw [← hw] at hd
  exact CoreData.col_close hn₀ hn hx hd hc hi ht ha hg

end HawkingRadiation.WaveCert
