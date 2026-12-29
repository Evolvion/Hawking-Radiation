import HawkingRadiation.PackRun
import HawkingRadiation.PackGenerate
import HawkingRadiation.PackPanel
import HawkingRadiation.SignRate
import HawkingRadiation.SignGrowth

/-! # Checked sequences of coupled Schwarzschild steps -/

open Set
noncomputable section
namespace HawkingRadiation.Pack.Schwarzschild

open Response.Endpoint WaveCert

abbrev Data := ℚ × State × State

/-- Each pack carries the current radius and both wave states. The target
radius and Taylor order may vary between steps. -/
def advance (f : Bin) (n : ℕ) (u : ℚ × ℕ) (a : Data) : Option Data :=
  let p := rate f n a.1 u.1
  let rows := propose n u.2 p.basic a.2.1
  let ts := propose n u.2 p a.2.2 rows
  if check f a.1 u.1 && dualPanel n p a.2.1 a.2.2 rows ts then
    some (u.1,result n rows,result n ts)
  else none

/-- Convenience form for a block using one radial Taylor order. -/
def step (n m : ℕ) (f : Bin) (S : ℚ) (a : Data) : Option Data :=
  advance f n (S,m) a

/-- The row error is affine in the number of panels. -/
def rowError (ε : ℝ) (j : ℕ) : ℝ := ε+j*stepError

/-- The paired error is quadratic because the homogeneous wave error
enters the source, without multiplicative growth of the variation. -/
def pairedError (ε δ : ℝ) (j : ℕ) : ℝ :=
  δ+j*(2*stepError+20*ε)+10*(j:ℝ)*(j+1)*stepError

structure Track (k x : ℝ) (n : ℕ) (a : Data) (ε δ : ℝ) : Prop where
  lower : Response.Endpoint.radius ≤ (a.1:ℝ)
  upper : scale*k*a.1 ≤ 48
  data : ∃ c t : Vec, a.2.1.Valid n x c ∧ a.2.2.Valid n x t ∧
    OuterApprox k a.1 c t ε δ ∧ N t ≤ 1000+5000*travel k a.1+ε

variable {a b : Data} {u : ℚ × ℕ} {f : Bin} {k x ε δ : ℝ} {n m : ℕ}

theorem correct (ha : advance f n u a = some b)
    (hx : |x| ≤ 1) (hn : n ≤ 128) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (h : Track k x n a ε δ) (he : ε ≤ 1) :
    Track k x n b (ε+stepError) (δ+2*(stepError+10*(ε+stepError))) := by
  obtain ⟨hl,hu,c,t,hc,ht,ho,hT⟩ := h
  simp only [advance] at ha
  split at ha
  next hh =>
    rw [Bool.and_eq_true] at hh
    obtain rfl := Option.some.inj ha
    obtain ⟨hd,hb,hr,hs⟩ := sound n hx hf.symm hh.1
    have hC := ho.cap hk (radius_gt.trans_le hl) hu he
    have hm := (travel_range hk hw hl hu).2
    obtain ⟨C,T,hp,hc',ht',h₁,h₂⟩ := dual_ok hn hx hd hb hr hc (hC.trans (by norm_num))
      ht (by linarith only [hm,hT,he]) hs hh.2
    subst c t
    have ho' := hp.propagate hk ho
    have hT' := hp.tangent_cap hk hC (by norm_num [stepError]) hT
    rw [add_sub_cancel] at hb ho' hT'
    exact ⟨hb,(mul_le_mul_of_nonneg_left (sub_neg.mp hd).le (mul_pos Response.Endpoint.scale_pos hk).le).trans hu,
      C 1,T 1,h₁,h₂,ho',hT'⟩
  contradiction

theorem row_succ (ε : ℝ) (j : ℕ) : rowError ε (j+1) = rowError (ε+stepError) j := by
  unfold rowError
  push_cast
  ring

theorem paired_succ (ε δ : ℝ) (j : ℕ) : pairedError ε δ (j+1) =
    pairedError (ε+stepError) (δ+2*(stepError+10*(ε+stepError))) j := by
  unfold pairedError
  push_cast
  ring

theorem run_sound {us : List (ℚ × ℕ)} (ha : run (advance f n) a us = some b)
    (hx : |x| ≤ 1) (hn : n ≤ 128) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (h : Track k x n a ε δ)
    (he : rowError ε us.length ≤ 1) :
    Track k x n b (rowError ε us.length) (pairedError ε δ us.length) := by
  induction us generalizing a ε δ with
  | nil =>
    simp only [run,Option.some.injEq] at ha
    simpa only [← ha,List.length_nil,rowError,pairedError,Nat.cast_zero,zero_mul,mul_zero,
      add_zero] using h
  | cons u us ih =>
    obtain ⟨c,hc,hb⟩ := run_cons ha
    have hl : ε ≤ 1 := (le_add_of_nonneg_right (by unfold stepError; positivity)).trans he
    rw [List.length_cons,row_succ] at he
    rw [List.length_cons,row_succ,paired_succ]
    exact ih hb (correct hc hx hn hf hk hw h hl) he

theorem run_step {rs : List ℚ} (ha : run (step n m f) a rs = some b)
    (hx : |x| ≤ 1) (hn : n ≤ 128) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (h : Track k x n a ε δ)
    (he : rowError ε rs.length ≤ 1) :
    Track k x n b (rowError ε rs.length) (pairedError ε δ rs.length) := by
  have hh : run (advance f n) a (rs.map fun S => (S,m)) = some b := by
    suffices ∀ (qs : List ℚ) (s : Data), run (advance f n) s (qs.map fun S => (S,m)) =
        run (step n m f) s qs from (this _ _).trans ha
    intro qs
    induction qs with
    | nil => intro _; rfl
    | cons q qs ih =>
      intro _
      simp only [List.map_cons,run,step,ih]
  simpa only [List.length_map] using run_sound hh hx hn hf hk hw h (by rwa [List.length_map])

end HawkingRadiation.Pack.Schwarzschild
