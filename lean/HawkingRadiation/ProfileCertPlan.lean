import HawkingRadiation.ProfileCertChain

/-! # Soundness of a full layer certificate -/

open Real Set
noncomputable section
namespace HawkingRadiation.ProfileCert
open FiniteLayer

structure Plan where
  b : Box
  start : State
  middle : State
  finish : State
  left : List Panel
  right : List Panel
  ends : Ends

def Plan.panels (a : Plan) := a.left ++ a.right

structure Plan.Proof (a : Plan) (e : Data) : Prop where
  setup : Setup a.b.real e
  init : Initial a.b.real a.start.real a.ends
  final : Final a.b.real a.finish.real a.ends
  coord : a.middle.real.x = 0
  half : a.middle.real.P = 1/2
  first : links a.start a.middle a.left = true
  last : links a.middle a.finish a.right = true
  left : run a.b false a.left = true
  right : run a.b true a.right = true

structure Plan.Certified (a : Plan) (e : Data) : Prop where
  setup : Setup a.b.real e
  start : a.start.real.x = -1
  finish : a.finish.real.x = 1
  chain : Chain a.start a.panels a.finish
  ends : a.ends.Accurate e
  ready : ∀ p ∈ a.panels, Panel.Ready a.b e p

variable {a : Plan} {e : Data} {s t : State} {ps : List Panel}

private theorem first_property {P : Point → Prop} (h : Chain s ps t)
    (hs : s.real.x = -1) (ht : t.real.x = 1)
    (hp : ∀ p ∈ ps, ∀ y ∈ Icc (0:ℝ) 1, P (p.real.atPoint y)) : P s.real := by
  cases h with
  | nil => linarith only [hs,ht]
  | cons p _ =>
    rw [← Panel.first_eq]
    exact hp p List.mem_cons_self _ (left_mem_Icc.mpr zero_le_one)

theorem Plan.Proof.sound (h : a.Proof e) : a.Certified e := by
  have hl := links_sound h.first
  have hr := links_sound h.last
  have lc := hl.append hr
  have hc := certify_cutoff hl hr h.coord h.half h.left h.right
  obtain ⟨_,ha⟩ := certify_lapse h.setup lc hc h.final
  have hs : a.start.real.GoodA a.b.real e :=
    first_property (P := fun w => w.GoodA a.b.real e) lc h.init.coord h.final.coord
      (fun p hp => (ha p hp).goodA)
  obtain ⟨hcG,hg⟩ := certify_metric h.setup lc ha h.init hs
  have hf := Point.goodG_of_cost h.final.coord.le hcG
  obtain ⟨_,hap,hq⟩ := h.init.accurate h.setup hs
  obtain ⟨hm,hn⟩ := h.final.accurate h.setup hf
  exact ⟨h.setup,h.init.coord,h.final.coord,lc,⟨hap,hq,hm,hn⟩,hg⟩

/-- At every radius inside the layer a certified polynomial evaluates the
actual inverse optical speed with error ≤ ε in the x coordinate. -/
theorem Plan.Certified.cover (h : a.Certified e) {r : ℝ} (hr : r ∈ Icc e.lo e.R) :
    ∃ p ∈ a.panels, ∃ y ∈ Icc (0:ℝ) 1,
      a.b.real.r (p.real.x y) = r ∧ |p.real.T y - a.b.real.d/e.model.g r| ≤ ε := by
  let x := (r-a.b.real.c)/a.b.real.d
  have hx : x ∈ Icc a.start.real.x a.finish.real.x := by
    rw [h.start,h.finish]
    refine ⟨(le_div_iff₀ h.setup.d.1).mpr ?_,(div_le_iff₀ h.setup.d.1).mpr ?_⟩
    · linarith only [hr.1,h.setup.lo]
    linarith only [hr.2,h.setup.hi]
  have hn : a.panels ≠ [] := by
    intro hn
    have hc := h.chain
    rw [hn] at hc
    have hs := h.start
    rw [hc.nil_eq,h.finish] at hs
    norm_num at hs
  obtain ⟨p,hp,y,hy,he⟩ := h.chain.cover hx hn (fun p hp => (h.ready _ hp).toChecked.width)
  have he' : a.b.real.r (p.real.x y) = r := by
    rw [he,Params.r]
    unfold x
    rw [mul_div_cancel₀ _ h.setup.d.1.ne',add_sub_cancel]
  exact ⟨p,hp,y,hy,he',by simpa only [he'] using (h.ready _ hp).optical y hy⟩

theorem hot_setup {b : Box} (h : b.real = ⟨1.0001,0.00005,0.1,0.9⟩) :
    Setup b.real hot := by
  rw [h]
  constructor
  · norm_num
  · norm_num
  · norm_num
  · change (1.00005:ℝ) = 1.0001-0.00005; norm_num
  · change (1.00015:ℝ) = 1.0001+0.00005; norm_num
  · change (1.00015:ℝ) ≤ 7; norm_num
  · change (1.00005:ℝ)-1 ≤ 128*0.00005; norm_num
  · rfl
  · rfl
  · rfl

theorem outer_setup {b : Box} {τ L : ℝ} (ht : τ ∈ Icc (0.056:ℝ) 0.0568)
    (hL : L ∈ Icc (0:ℝ) 0.002) (h : b.real = ⟨6.4,0.05,L,τ⟩) :
    Setup b.real (outer τ L ht hL) := by
  rw [h]
  constructor
  · norm_num
  · exact ⟨hL.1,hL.2.trans (by norm_num)⟩
  · exact ⟨(by norm_num : (0:ℝ) ≤ 0.056).trans ht.1,ht.2.trans (by norm_num)⟩
  · change (6.35:ℝ) = 6.4-0.05; norm_num
  · change (6.45:ℝ) = 6.4+0.05; norm_num
  · change (6.45:ℝ) ≤ 7; norm_num
  · change (6.35:ℝ)-1 ≤ 128*0.05; norm_num
  · rfl
  · rfl
  · rfl

end HawkingRadiation.ProfileCert
