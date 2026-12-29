import HawkingRadiation.LeadingExtension

/-!
# Complete monotonicity at a finite join

The full diagonal with left load p/Φ and right Neumann value m is
m/(1 + (p/Φ)m). Its reciprocal is a sum of two Bernstein impedances.
Differences, transported all the way to a, factor as the product of the
two transmitted fluxes and the original right-wall difference.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat
open HawkingRadiation.Uniform.Weyl (Segment)

variable {a d b x : ℝ} {v w w' R R' : ℝ → ℝ} {U Q V P : ℝ → ℝ → ℝ}

def joined (a d : ℝ) (v R : ℝ → ℝ) (x : ℝ) := R x/(1+load a v d x * R x)

theorem right_impedance (h : Family d b w U Q) :
    Bernstein (fun y => 1 / U d y) := by
  let F := fun r y => Q r y / U r y
  have hd := (h 1 zero_lt_one).order
  have hh : Bernstein (F d) := by
    apply right_riccati (F := F) (a := d) (b := b) _ _ _ _ d (left_mem_Icc.mpr hd)
    · exact fun y hy => (h y hy).cQ.div (h y hy).cU (fun _ hr => ((h y hy).field_pos hr).ne')
    · intro r hr y hy
      exact (div_pos ((h y hy).flux_pos hr) ((h y hy).field_pos hr)).le
    · apply bern_congr (bern_scale sqrt_bernstein (sq_nonneg b))
      intro y hy
      have hp : 0 < U b y := (h y hy).field_pos (right_mem_Icc.mpr hd)
      have ht : Q b y = sqrt y * b^2 * U b y := (h y hy).terminal
      unfold F
      rw [ht,mul_div_cancel_right₀ _ hp.ne',mul_comm]
    intro r hr
    have hv := (h 1 zero_lt_one).speed r hr
    refine ⟨w r/r^2,0,w r*r^2,by positivity,le_rfl,by positivity,?_⟩
    intro y hy
    have hp : 0 < U r y := (h y hy).field_pos (Ioo_subset_Icc_self hr)
    have hr' := (h y hy).left.trans hr.1
    apply (((h y hy).dQ r hr).fun_div ((h y hy).dU r hr) hp.ne').congr_deriv
    unfold F
    field_simp
    ring
  exact bern_congr hh (fun y hy => by unfold F; rw [show Q d y = 1 from (h y hy).start])

theorem scaled_right (h : Family d b w U Q) : Bernstein (fun y => y * U d y) := by
  have hd := (h 1 zero_lt_one).left
  refine bern_congr (bern_scale (h.bernstein (left_mem_Icc.mpr (h 1 zero_lt_one).order))
    (show 0 ≤ 1/d^2 by positivity)) ?_
  intro y hy
  simp only [Heat.M,admittance,show Q d y = 1 from (h y hy).start]
  field_simp

theorem joined_cm (s : Segment a d v) (h : Family d b w U Q) :
    CM (joined a d v (U d)) := by
  have hl := load_bernstein s (right_mem_Icc.mpr s.order)
  have hp (y : ℝ) (hy : 0 < y) : 0 < U d y := (h y hy).field_pos (left_mem_Icc.mpr (h y hy).order)
  have hm := bern_add hl (right_impedance h)
  apply cm_congr (bern_reciprocal hm (fun y hy =>
    add_pos_of_nonneg_of_pos (hl.1 y hy) (one_div_pos.mpr (hp y hy))))
  intro y hy
  unfold joined
  have he := hp y hy
  have ht := hl.1 y hy
  field_simp
  ring

theorem through_family (s : Segment a d v) (hv : ∀ r ∈ Icc a d, 0 ≤ v r)
    (h : Family d b w U Q) : CM (through a d v (U d)) :=
  through_cm s hv (fun y hy => (h y hy).field_pos (left_mem_Icc.mpr (h y hy).order))
    (scaled_right h)

theorem joined_gap (s : Segment a d v) (hv : ∀ r ∈ Icc a d, 0 ≤ v r)
    (h : Family d b w U Q) (h' : Family d b w' V P)
    (hc : CM (fun y => V d y - U d y)) :
    CM (fun y => delay (phi a v) d y * joined a d v (V d) y -
      delay (phi a v) d y * joined a d v (U d) y) := by
  apply cm_congr (((through_family s hv h).mul (through_family s hv h')).mul hc)
  intro y hy
  have hf := phi_positive s (right_mem_Icc.mpr s.order) hy
  have hq : 0 ≤ flux a v d y := (s.left_positive hy (right_mem_Icc.mpr s.order)).2
  have h₀ : 0 < U d y := (h y hy).field_pos (left_mem_Icc.mpr (h y hy).order)
  have h₁ : 0 < V d y := (h' y hy).field_pos (left_mem_Icc.mpr (h' y hy).order)
  have hE (m : ℝ) (hm : 0 < m) :
      1+load a v d y*m = (phi a v d y + flux a v d y*m)/phi a v d y := by
    unfold load; field_simp
  rw [through,through,joined,joined,hE _ h₁,hE _ h₀,delay]
  field_simp
  ring

end HawkingRadiation.Leading
