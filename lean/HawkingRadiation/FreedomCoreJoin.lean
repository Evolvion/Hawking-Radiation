import HawkingRadiation.FreedomCoreField

/-! # Smooth splicing to the exact virtual core -/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom
open HawkingRadiation.Freedom.Inner

variable {δ γ ε R r : ℝ} {u v : ℝ → ℝ}

def stitch (δ R : ℝ) (u v : ℝ → ℝ) (r : ℝ) :=
  if join δ < r then v (r/R) else u r

def Agrees (δ R : ℝ) (u v : ℝ → ℝ) :=
  ∀ r ∈ Ioo (edge δ) 2, u r = v (r/R)

theorem left (R : ℝ) (u v : ℝ → ℝ) (hr : r ≤ join δ) :
    stitch δ R u v r = u r := ite_eq_right hr.not_gt

theorem nearRight (R : ℝ) (u v : ℝ → ℝ) (hr : join δ < r) :
    stitch δ R u v =ᶠ[𝓝 r] fun s => v (s/R) := by
  filter_upwards [lt_mem_nhds hr] with s hs using ite_eq_left hs

theorem Agrees.nearLeft (ha : Agrees δ R u v) (hd : δ ∈ Ioc (0:ℝ) (1/100))
    (hr : r ≤ join δ) : stitch δ R u v =ᶠ[𝓝 r] u := by
  have hr' : r < 2 := by linarith [(join_bounds hd).2]
  filter_upwards [gt_mem_nhds hr'] with s hs
  unfold stitch
  split
  · rename_i h
    exact (ha _ ⟨(edge_lt hd.1).trans h,hs⟩).symm
  · rfl

theorem Agrees.right (ha : Agrees δ R u v) (hd : δ ∈ Ioc (0:ℝ) (1/100))
    (hr : join δ ≤ r) : stitch δ R u v r = v (r/R) := by
  rcases hr.eq_or_lt with rfl|hr
  · rw [left _ _ _ le_rfl]
    exact ha _ ⟨edge_lt hd.1,by linarith [(join_bounds hd).2]⟩
  exact ite_eq_left hr

theorem Agrees.smooth (ha : Agrees δ R u v) (hd : δ ∈ Ioc (0:ℝ) (1/100))
    (hR : 0 < R) (hu : ContDiffOn ℝ ∞ u (Ioi 0)) (hv : ContDiffOn ℝ ∞ v (Ioi 0)) :
    ContDiffOn ℝ ∞ (stitch δ R u v) (Ioi 0) := by
  intro r hr
  apply ContDiffAt.contDiffWithinAt
  have hr₀ := mem_Ioi.mp hr
  rcases le_or_gt r (join δ) with h|h
  · exact (hu.contDiffAt (lt_mem_nhds hr₀)).congr_of_eventuallyEq (ha.nearLeft hd h)
  · have hh : ContDiffAt ℝ ∞ (fun s => v (s/R)) r :=
      (hv.contDiffAt (lt_mem_nhds (div_pos hr₀ hR))).comp r (contDiffAt_id.div_const R)
    exact hh.congr_of_eventuallyEq (nearRight _ _ _ h)

theorem derivRight {q : ℝ} (u : ℝ → ℝ) (hR : 0 < R) (hr : join δ < r)
    (hd : HasDerivAt v (q/(r/R)) (r/R)) : HasDerivAt (stitch δ R u v) (q/r) r := by
  have hh := hd.scomp r ((hasDerivAt_id' r).div_const R)
  refine (hh.congr_of_eventuallyEq (nearRight _ _ _ hr)).congr_deriv ?_
  rw [smul_eq_mul,div_div_eq_mul_div]
  field_simp

def coreA (δ : ℝ) := Layer.A lStar δ 0
def innerA (δ γ r : ℝ) := coreA δ * A δ γ r

theorem coreA_pos (δ : ℝ) : 0 < coreA δ := exp_pos _

namespace Fit
variable (h : Fit δ γ ε R)

theorem valid (h : Fit δ γ ε R) : δ ∈ Ioc (0:ℝ) (1/4) :=
  ⟨h.range.1,by linarith [h.range.2]⟩

def base (h : Fit δ γ ε R) := Layer.exterior lStar_mem h.valid

theorem base_smooth : Layer.Smooth h.base := Layer.exterior_smooth lStar_mem h.valid

theorem agree :
    Agrees δ R (f δ γ ε) h.base.f ∧ Agrees δ R (innerA δ γ) h.base.A ∧
    Agrees δ R (E δ γ ε) h.base.E ∧ Agrees δ R (P δ γ ε) h.base.P ∧
    Agrees δ R (S δ γ ε) h.base.S := by
  have hh (r : ℝ) (hr : r ∈ Ioo (edge δ) 2) :
      f δ γ ε r = h.base.f (r/R) ∧ innerA δ γ r = h.base.A (r/R) ∧
      E δ γ ε r = h.base.E (r/R) ∧ P δ γ ε r = h.base.P (r/R) ∧
      S δ γ ε r = h.base.S (r/R) := by
    have hr' : 0 < r := (show 0 < edge δ by have := h.range.1; unfold edge; positivity).trans hr.1
    have hu : r/R ≤ 3 := (div_le_iff₀ h.pos_radius).mpr (by linarith [hr.2,h.bounds.1])
    obtain ⟨hf,ha,hq,hU⟩ := Layer.core_region lStar_mem h.valid (div_pos hr' h.pos_radius) hu
    obtain ⟨hf',ha',hq',hU'⟩ := h.overlap hr.1
    change f δ γ ε r = Layer.Fr lStar δ (r/R) ∧ innerA δ γ r = Layer.Ar lStar δ (r/R) ∧
      E δ γ ε r = Layer.Er lStar δ (r/R) ∧ P δ γ ε r = -Layer.Qr lStar δ (r/R)/2 ∧
      S δ γ ε r = Layer.Er lStar δ (r/R)
    simp [hf,ha,hq,hU,hf',ha',hq',hU',innerA,E,P,S,coreA,Layer.Er,Layer.density]
  exact ⟨fun _ hr => (hh _ hr).1,fun _ hr => (hh _ hr).2.1,fun _ hr => (hh _ hr).2.2.1,
    fun _ hr => (hh _ hr).2.2.2.1,fun _ hr => (hh _ hr).2.2.2.2⟩

theorem smooth_fields :
    ContDiffOn ℝ ∞ (stitch δ R (f δ γ ε) h.base.f) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (stitch δ R (innerA δ γ) h.base.A) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (stitch δ R (E δ γ ε) h.base.E) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (stitch δ R (P δ γ ε) h.base.P) (Ioi 0) ∧
    ContDiffOn ℝ ∞ (stitch δ R (S δ γ ε) h.base.S) (Ioi 0) := by
  obtain ⟨hf,ha,he,hp,hs⟩ := h.agree
  obtain ⟨hf',he',hp',hs'⟩ := h.smooth
  obtain ⟨hf₀,ha₀,he₀,hp₀,hs₀⟩ := h.base_smooth
  exact ⟨hf.smooth h.range h.pos_radius hf' hf₀,
    ha.smooth h.range h.pos_radius (contDiffOn_const.mul (smooth_A δ γ).contDiffOn) ha₀,
    he.smooth h.range h.pos_radius he' he₀,hp.smooth h.range h.pos_radius hp' hp₀,
    hs.smooth h.range h.pos_radius hs' hs₀⟩

end Fit

end HawkingRadiation.Freedom
