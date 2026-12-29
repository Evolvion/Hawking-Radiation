import HawkingRadiation.ProfileCertGenerate

/-! # Wave propagation across the certified smooth layer

The mesh belongs to the certificate for the geometry. Its exact joins
suffice for any checked family of incident states, at every frequency
in the declared bin. -/

open Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open Transfer FiniteLayer
open WaveCert (Vec N Close col)

variable {e : Data} {b : Box} {p : Plan} {q : Panel} {g : ℝ → ℝ} {x k t η : ℝ}
  {n m : ℕ} {f : Pack.Bin} {A B : Pack.State} {v : Vec} {Q : Solution g k (Ioi t)}

theorem Panel.Ready.operator (h : Ready b e q) (hs : Setup b.real e) (n : ℕ)
    (ha : f.a ∈ Icc 0 (2^66)) (hb : f.b ∈ Icc 0 (2^66))
    (hx : |x| ≤ 1) (hw : t*k = f.freq x) (hg : ∀ r > 1, g (t*r) = e.model.g r) :
    (q.rate n f.a f.b).Valid n x
      (fun y => unit q.dr * (t*k) / g (t*(unit q.r + unit q.dr*y)))
      (fun y => 2 * |unit q.dr| / (unit q.r+unit q.dr*y)) 0 := by
  obtain ⟨A,B,C,F,hd,hc⟩ := h.rate_valid hs n ha hb hx
  have s := h.toChecked.shape hs
  rw [abs_of_pos s.dr.1]
  refine ⟨A,B,C,F,hd,hc.leading,?_,hc.damp,hc.force⟩
  intro y hy
  have hr := s.radius.trans_le (le_add_of_nonneg_right (mul_nonneg s.dr.1.le hy.1))
  rw [hw,Pack.Bin.freq_eq,hg _ hr]
  exact hc.turn _ hy

private theorem close_bound {u : Vec} (hv : Close u v η) (hu : N u ≤ 2) (he : η ≤ 1) :
    N v ≤ 100000 := by
  obtain ⟨z,hz,hv'⟩ := hv
  have hi := WaveCert.N_sub (z • u) (z • u - v)
  rw [sub_sub_cancel,WaveCert.N_mul,hz,one_mul] at hi
  linarith only [hi,hv',hu,he]

theorem Panel.Ready.apply_ok (h : Ready b e q) (hs : Setup b.real e)
    (hc : Panel.apply n m f q A = some B)
    (hn : n ≤ 128) (ha : f.a ∈ Icc 0 (2^66)) (hb : f.b ∈ Icc 0 (2^66))
    (hx : |x| ≤ 1) (hw : t*k = f.freq x) (ht : 0 < t)
    (hg : ∀ r > 1, g (t*r) = e.model.g r) (hi : Incoming Q)
    (hs₀ : A.Valid n x v) (hv : Close (col Q (b.real.r q.first.real.x)) v η)
    (he : η ≤ 1) :
    ∃ w, B.Valid n x w ∧ Close (col Q (b.real.r q.last.real.x)) w (η + Pack.stepError) := by
  have s := h.toChecked.shape hs
  rw [← first_eq] at hv
  change Close (col Q (b.real.r (q.real.x 0))) v η at hv
  rw [h.toChecked.coordinates.2.1,mul_zero,add_zero] at hv
  rw [← last_eq]
  change ∃ w, B.Valid n x w ∧ Close (col Q (b.real.r (q.real.x 1))) w _
  rw [h.toChecked.coordinates.2.1,mul_one]
  have hu := close_bound hv (WaveCert.N_col hi ht s.radius) he
  have hr := h.operator hs n ha hb hx hw hg
  rw [Panel.apply] at hc
  split at hc
  next hcheck =>
    obtain ⟨w,hw,hp⟩ := Pack.panel_ok hn hx s.radius
      (s.radius.trans (lt_add_of_pos_right _ s.dr.1)) hr hs₀ hu hcheck
    rw [← Option.some.inj hc]
    exact ⟨w,hw,hp.col_close ht s.dr.1.le hv⟩
  next => contradiction

theorem Chain.wave {s u : State} {qs : List Panel} (h : Chain s qs u)
    (hr : ∀ q ∈ qs, Panel.Ready b e q) (hs : Setup b.real e)
    (hc : Pack.run (Panel.apply n m f) A qs = some B)
    (hn : n ≤ 128) (ha : f.a ∈ Icc 0 (2^66)) (hb : f.b ∈ Icc 0 (2^66))
    (hx : |x| ≤ 1) (hw : t*k = f.freq x) (ht : 0 < t)
    (hg : ∀ r > 1, g (t*r) = e.model.g r) (hi : Incoming Q)
    (hs₀ : A.Valid n x v) (hv : Close (col Q (b.real.r s.real.x)) v η)
    (he : η + qs.length*Pack.stepError ≤ 1) :
    ∃ w, B.Valid n x w ∧ Close (col Q (b.real.r u.real.x)) w (η + qs.length*Pack.stepError) := by
  induction h generalizing A v η with
  | nil =>
    simp only [Pack.run,Option.some.injEq] at hc
    exact ⟨v,hc ▸ hs₀,by simpa using hv⟩
  | @cons u qs q _ ih =>
    rw [List.forall_mem_cons] at hr
    obtain ⟨C,hq,hc'⟩ := Pack.run_cons hc
    have hh : η + ((q::qs).length:ℝ)*Pack.stepError =
        η+Pack.stepError+(qs.length:ℝ)*Pack.stepError := by
      rw [List.length_cons]
      push_cast
      ring
    rw [hh] at he ⊢
    have he' : η ≤ 1 := by
      have hp : 0 ≤ Pack.stepError := by norm_num [Pack.stepError]
      linarith only [he,hp,mul_nonneg (Nat.cast_nonneg (α := ℝ) qs.length) hp]
    obtain ⟨w,hs',hv'⟩ := hr.1.apply_ok hs hq hn ha hb hx hw ht hg hi hs₀ hv he'
    exact ih hr.2 hc' hs' hv' he

/-- The state error is additive, paying exactly one step error per panel
of the verified plan, with no separate joining or coordinate errors. -/
theorem Plan.Certified.wave (h : p.Certified e)
    (hc : Pack.run (Panel.apply n m f) A p.panels = some B)
    (hn : n ≤ 128) (ha : f.a ∈ Icc 0 (2^66)) (hb : f.b ∈ Icc 0 (2^66))
    (hx : |x| ≤ 1) (hw : t*k = f.freq x) (ht : 0 < t)
    (hg : ∀ r > 1, g (t*r) = e.model.g r) (hi : Incoming Q)
    (hs₀ : A.Valid n x v) (hv : Close (col Q e.lo) v η)
    (he : η + p.panels.length*Pack.stepError ≤ 1) :
    ∃ w, B.Valid n x w ∧ Close (col Q e.R) w (η+p.panels.length*Pack.stepError) := by
  have h₀ : p.b.real.r p.start.real.x = e.lo := by rw [h.start,h.setup.left]
  have h₁ : p.b.real.r p.finish.real.x = e.R := by rw [h.finish,h.setup.right]
  rw [← h₀] at hv
  rw [← h₁]
  exact h.chain.wave h.ready h.setup hc hn ha hb hx hw ht hg hi hs₀ hv he

end HawkingRadiation.ProfileCert
