import HawkingRadiation.WaveCertTailBuild

/-! # From an accepted tail certificate to the physical outgoing data -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

def TailData.result (d : TailData) (n m : ℕ) :=
  d.out n (issue n (d.propose n m unit))

def TailData.tangent (d : TailData) (n m : ℕ) :=
  let v := d.propose n m unit
  d.out n (issue n (d.propose n m 0 v)) (issue n v)

variable {d : TailData} {n m : ℕ} {x Z α γ a b : ℝ}

theorem TailData.accepted (hn : n ≤ 128) (hx : |x| ≤ 1) (hd : d.Accurate x Z α γ a b)
    {rows : List (ℤ × ℤ)} {s : ℤ} {r : ℝ} (hs : Entry s n x r)
    {q : Trace} {Q : Pair} (hq : q.Rep n Q) (hc : d.accept n rows s q) :
    ∃ (P : Pair) (w : Vec), (issue n rows).Rep n P ∧ P.val x 0 = (r:ℂ) ∧
      (∀ y ∈ Ioo (0:ℝ) 1, ‖farRes Z α γ y (P.val x) -
        farL (farChange a b y) (farG a b y) y (Q.val x)‖ ≤ 1/10^15) ∧
      (d.out n (issue n rows) q).Valid n x w ∧
      N (farRowChange Z α γ a b (Q.val x) (P.val x) - w) ≤ 1/10^16 := by
  simp only [accept,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨P,hP,h₀⟩ := trace_rep (show rows.length ≤ 128 by omega) hc.1.1.2 hs
  have he := hc.2
  simp only [endCheck,Bool.and_eq_true] at he
  obtain ⟨w,hw⟩ := State.exists_valid he.1.1.1.1 x
  exact ⟨P,w,hP,h₀,fun y hy => hd.error hn hc.1.1.1.2 hP hq hc.1.2 hx
    (by rw [abs_of_pos hy.1]; exact hy.2.le),hw,
    hd.edge hn hc.1.1.1.2 hP hq hc.2 hx hw⟩

theorem TailData.primal (hn₀ : 0 < n) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hd : d.Accurate x Z α γ a b) (hc : d.test n m) :
    ∃ (P : Pair) (w : Vec), (issue n (d.propose n m unit)).Rep n P ∧
      FarTrial Z α γ (P.val x) (1/10^15) ∧
      (d.result n m).Valid n x w ∧ N (farRow Z α γ (P.val x) - w) ≤ 1/10^16 := by
  obtain ⟨P,w,hp,h₀,he,hw,hb⟩ := accepted hn hx hd (one_entry hn₀ x) (Trace.blank_rep n) hc
  refine ⟨P,w,hp,⟨by simpa using h₀,P.differentiable x,?_,?_⟩,hw,?_⟩
  · rw [Pair.deriv_val]
    exact P.diff.differentiable x
  · intro y hy
    simpa [farL] using he y hy
  simpa [farRowChange,farRow] using hb

theorem TailData.dual_ok (hn₀ : 0 < n) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hd : d.Accurate x Z α γ a b) (hc : d.dual n m) :
    ∃ (M U : ℝ → ℂ) (w v : Vec),
      FarTrial Z α γ M (1/10^15) ∧ FarTangent Z α γ a b M U (1/10^15) ∧
      (d.result n m).Valid n x w ∧ N (farRow Z α γ M - w) ≤ 1/10^16 ∧
      (d.tangent n m).Valid n x v ∧ N (farRowChange Z α γ a b M U - v) ≤ 1/10^16 := by
  simp only [dual,Bool.and_eq_true] at hc
  obtain ⟨P,w,hp,hM,hw,hb⟩ := primal hn₀ hn hx hd (show d.test n m from hc.1)
  obtain ⟨Q,v,_,h₀,he,hv,hv'⟩ := accepted hn hx hd (Entry.zero n x) hp hc.2
  refine ⟨P.val x,Q.val x,w,v,hM,⟨by simpa using h₀,Q.differentiable x,?_,he⟩,hw,hb,hv,hv'⟩
  rw [Pair.deriv_val]
  exact Q.diff.differentiable x


theorem TailData.row_close {g : ℝ → ℝ} {k t R : ℝ} {P : Solution g k (Ioi t)}
    (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hd : d.Accurate x (t*k*R) α γ a b)
    (hc : d.test n m) (ho : Outgoing P) (hg : Speed g t) (ht : 0 < t)
    (hk : 0 < k) (hR : 1 < R) (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y)
    (ha : |α| ≤ 1) (hc' : |γ| ≤ 1) (hz : 32 ≤ t*k*R) :
    ∃ w, (d.result n m).Valid n x w ∧ Close (WaveCert.row P R) w (1/10^14) := by
  obtain ⟨_,w,_,hM,hw,hb⟩ := primal hn₀ hn hx hd hc
  exact ⟨w,hw,((hM.row_close ho hg ht hk hR hf ha hc' hz).round hb).mono (by norm_num)⟩

end HawkingRadiation.WaveCert
