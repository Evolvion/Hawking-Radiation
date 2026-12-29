import HawkingRadiation.HeatBernsteinODE

/-! # A resolvent on a finite radial interval with a constant-radius lead

The two first-order equations are in the outward radius r with dy/dr = v.
The energy variable is x = s². No spectral-parameter derivatives are
assumed. We derive positivity, the two Riccati identities, and all mixed
finite-difference signs directly from the radial boundary-value problem.
-/

open Filter Real Set
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Heat

/-- Resolvent solution normalized to unit flux on the left. The terminal
condition is the exact decaying condition on the constant-radius lead. -/
structure Lead (a b : ℝ) (v U Q : ℝ → ℝ) (x : ℝ) : Prop where
  left : 0 < a
  order : a ≤ b
  energy : 0 < x
  speed : ∀ r ∈ Ioo a b, 0 ≤ v r
  bounded : ∃ V, 0 ≤ V ∧ ∀ r ∈ Ioo a b, v r ≤ V
  cU : ContinuousOn U (Icc a b)
  cQ : ContinuousOn Q (Icc a b)
  dU : ∀ r ∈ Ioo a b, HasDerivAt U (-(v r * Q r / r^2)) r
  dQ : ∀ r ∈ Ioo a b, HasDerivAt Q (-(x * v r * r^2 * U r)) r
  start : Q a = 1
  terminal : Q b = sqrt x * b^2 * U b

variable {a b x r : ℝ} {v u q : ℝ → ℝ}

namespace Lead

variable (h : Lead a b v u q x)

include h

theorem radius (hr : r ∈ Icc a b) : 0 < r := h.left.trans_le hr.1

theorem terminal_ne : q b ≠ 0 := by
  obtain ⟨V,hV,hv⟩ := h.bounded
  have hx := h.energy
  have ha := h.left
  have hb := ha.trans_le h.order
  have hs := sqrt_pos.mpr hx
  let c := 2*sqrt x*V
  let E := fun r => q r ^ 2 + x * r ^ 4 * u r ^ 2
  let W := fun r => exp (c*r) * E r
  have hD (r : ℝ) (hr : r ∈ Ioo a b) : ∃ d, HasDerivAt W d r ∧ 0 ≤ d := by
    have hr' := ha.trans hr.1
    have he : HasDerivAt E (4*x*r^3*u r^2 - 4*x*v r*r^2*u r*q r) r := by
      apply (((h.dQ r hr).fun_pow 2).fun_add
        ((((hasDerivAt_id' r).fun_pow 4).const_mul x).fun_mul
          ((h.dU r hr).fun_pow 2))).congr_deriv
      field_simp
      ring
    refine ⟨_, (((hasDerivAt_id' r).const_mul c).exp).fun_mul he, ?_⟩
    have h₀ : 0 ≤ E r := by unfold E; positivity
    have h₁ := mul_nonneg (sub_nonneg.mpr (hv r hr)) h₀
    have h₂ := mul_nonneg (h.speed r hr) (sq_nonneg (q r - sqrt x*r^2*u r))
    have h₃ : 0 ≤ 2*sqrt x * ((V-v r)*E r + v r*(q r - sqrt x*r^2*u r)^2) := by
      exact mul_nonneg (by positivity) (add_nonneg h₁ h₂)
    have h₄ : c * E r + (4*x*r^3*u r^2 - 4*x*v r*r^2*u r*q r) ≥ 0 := by
      unfold c E
      unfold E at h₃
      ring_nf at h₃
      simp only [show (sqrt x)^3 = x * sqrt x by rw [show (3:ℕ) = 2+1 by rfl, pow_succ,sq_sqrt hx.le], sq_sqrt hx.le] at h₃
      linarith only [h₃, show 0 ≤ 4*x*r^3*u r^2 by positivity]
    linarith only [mul_nonneg (exp_pos (c*r)).le h₄]
  have hm : MonotoneOn W (Icc a b) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
    · have hq := h.cQ
      have hu := h.cU
      unfold W E
      fun_prop
    · rw [interior_Icc]
      exact fun _ hr => (hD _ hr).choose_spec.1.differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      obtain ⟨_,hd,hp⟩ := hD s hs
      rwa [hd.deriv]
  intro hz
  have hu : u b = 0 := (mul_eq_zero.mp (h.terminal.symm.trans hz)).resolve_left (by positivity)
  have he := hm (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order
  simp only [W,E,h.start,hz,hu,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero] at he
  exact (by positivity : 0 < exp (c*a) * ((1:ℝ)^2 + x*a^4*u a^2)).not_ge he

theorem product_pos (hr : r ∈ Icc a b) : 0 < u r * q r := by
  have hx := h.energy
  have hb := h.left.trans_le h.order
  have hz : u b ≠ 0 := by
    intro hz
    exact h.terminal_ne (by rw [h.terminal,hz,mul_zero])
  have hp : 0 < u b * q b := by
    rw [h.terminal, mul_left_comm, ← sq]
    positivity
  have hm : AntitoneOn (fun s => u s * q s) (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (h.cU.mul h.cQ)
    · rw [interior_Icc]
      exact fun s hs => ((h.dU s hs).fun_mul (h.dQ s hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((h.dU s hs).mul (h.dQ s hs)).deriv]
      have hv := h.speed s hs
      have h₁ : 0 ≤ v s * q s ^ 2 / s ^ 2 := by positivity
      have h₂ : 0 ≤ x * v s * s ^ 2 * u s ^ 2 := by positivity
      simp only [div_eq_mul_inv] at h₁ ⊢
      linarith only [h₁,h₂]
  exact hp.trans_le (hm hr (right_mem_Icc.mpr h.order) hr.2)

theorem flux_pos (hr : r ∈ Icc a b) : 0 < q r := by
  by_contra! hq
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc' hr.1
    (h.cQ.mono (Icc_subset_Icc_right hr.2)) (show (0:ℝ) ∈ Icc (q r) (q a) from
      ⟨hq,by rw [h.start]; norm_num⟩)
  have hp := h.product_pos (Icc_subset_Icc_right hr.2 hs)
  rw [he,mul_zero] at hp
  exact lt_irrefl _ hp

theorem field_pos (hr : r ∈ Icc a b) : 0 < u r :=
  pos_of_mul_pos_left (h.product_pos hr) (h.flux_pos hr).le

end Lead

def admittance (u q : ℝ → ℝ) (x r : ℝ) := x * r^2 * u r / q r

def deficit (u q : ℝ → ℝ) (x r : ℝ) := 1 - (admittance u q x r)^2 / x

namespace Lead

variable (h : Lead a b v u q x)

include h

theorem admittance_pos (hr : r ∈ Icc a b) : 0 < admittance u q x r :=
  div_pos (mul_pos (mul_pos h.energy (sq_pos_of_pos (h.radius hr))) (h.field_pos hr)) (h.flux_pos hr)

theorem admittance_end : admittance u q x b = sqrt x := by
  rw [admittance,div_eq_iff (h.flux_pos (right_mem_Icc.mpr h.order)).ne',h.terminal]
  linarith only [congrArg (fun z => z*b^2*u b) (sq_sqrt h.energy.le)]

theorem deficit_end : deficit u q x b = 0 := by
  rw [deficit,h.admittance_end,sq_sqrt h.energy.le,div_self h.energy.ne',sub_self]

theorem admittance_continuous : ContinuousOn (admittance u q x) (Icc a b) :=
  ((continuousOn_const.mul (continuousOn_id.pow 2)).mul h.cU).div h.cQ
    (fun _ hr => (h.flux_pos hr).ne')

theorem deficit_continuous : ContinuousOn (deficit u q x) (Icc a b) :=
  continuousOn_const.sub ((h.admittance_continuous.pow 2).div_const _)

theorem riccati (hr : r ∈ Ioo a b) :
    HasDerivAt (admittance u q x)
      (v r * ((admittance u q x r)^2-x) + (2/r) * admittance u q x r) r := by
  have hr' := h.left.trans hr.1
  have hq := h.flux_pos (Ioo_subset_Icc_self hr)
  apply (((((hasDerivAt_id' r).fun_pow 2).const_mul x).fun_mul (h.dU r hr)).fun_div
    (h.dQ r hr) hq.ne').congr_deriv
  unfold admittance
  field_simp
  ring

theorem deficit_ode (hr : r ∈ Ioo a b) :
    HasDerivAt (deficit u q x) ((2*v r*admittance u q x r + 4/r)*deficit u q x r - 4/r) r := by
  have hx := h.energy
  have hr' := h.left.trans hr.1
  apply ((((h.riccati hr).fun_pow 2).div_const x).const_sub 1).congr_deriv
  unfold deficit
  field_simp
  ring

theorem flux_ode (hr : r ∈ Ioo a b) :
    HasDerivAt q (-(v r * admittance u q x r * q r)) r := by
  have hq := h.flux_pos (Ioo_subset_Icc_self hr)
  apply (h.dQ r hr).congr_deriv
  unfold admittance
  field_simp

theorem deficit_nonneg (hr : r ∈ Icc a b) : 0 ≤ deficit u q x r := by
  apply backward_nonneg hr.2 (h.deficit_continuous.mono (Icc_subset_Icc_left hr.1))
    h.deficit_end.ge
  intro s hs hp
  have hs' : s ∈ Ioo a b := ⟨hr.1.trans_lt hs.1,hs.2⟩
  have hm := h.admittance_pos (Ioo_subset_Icc_self hs')
  have hv := h.speed s hs'
  have hu := h.left.trans hs'.1
  exact ⟨_,h.deficit_ode hs',sub_nonpos.mpr
    ((mul_nonpos_of_nonneg_of_nonpos (by positivity) hp.le).trans (by positivity))⟩

theorem admittance_le (hr : r ∈ Icc a b) : admittance u q x r ≤ sqrt x := by
  have hu := h.deficit_nonneg hr
  unfold deficit at hu
  exact le_sqrt_of_sq_le ((div_le_iff₀ h.energy).mp (sub_nonneg.mp hu) |>.trans_eq (one_mul _))

/-- The diagonal bound at the wall. The same calculation holds at any
radius after division by the local flux. -/
theorem diagonal_le (hr : r ∈ Icc a b) :
    u r / q r ≤ 1/(sqrt x * r^2) := by
  have hm := h.admittance_le hr
  have hx := h.energy
  have hr' := h.radius hr
  have hq := h.flux_pos hr
  have hs := sqrt_pos.mpr hx
  rw [admittance, div_le_iff₀ hq] at hm
  rw [div_le_div_iff₀ hq (by positivity)]
  apply le_of_mul_le_mul_left _ hs
  linarith only [hm,congrArg (fun z => z * r^2 * u r) (sq_sqrt hx.le)]

theorem wall_le : u a ≤ 1/(sqrt x * a^2) := by
  simpa only [h.start,div_one] using h.diagonal_le (left_mem_Icc.mpr h.order)

end Lead

/-- Energy families are indexed by radius first. -/
def Family (a b : ℝ) (v : ℝ → ℝ) (U Q : ℝ → ℝ → ℝ) :=
  ∀ x : ℝ, 0 < x → Lead a b v (fun r => U r x) (fun r => Q r x) x

def M (U Q : ℝ → ℝ → ℝ) (r x : ℝ) :=
  admittance (fun s => U s x) (fun s => Q s x) x r

def Z (U Q : ℝ → ℝ → ℝ) (r x : ℝ) :=
  deficit (fun s => U s x) (fun s => Q s x) x r

def kernel (U Q : ℝ → ℝ → ℝ) (r x : ℝ) := (1/r^2) * (Q r x * Q r x * Z U Q r x)

namespace Family

variable {U Q : ℝ → ℝ → ℝ} (h : Family a b v U Q)

include h

theorem bernstein (hr : r ∈ Icc a b) : Bernstein (M U Q r) := by
  have h₁ := h 1 zero_lt_one
  exact riccati_bernstein (F := M U Q) (v := v) (b := b) h₁.left h₁.speed
    (fun _ hx => (h _ hx).admittance_continuous)
    (fun _ hs _ hx => ((h _ hx).admittance_pos hs).le)
    (fun _ hx => (h _ hx).admittance_end) (fun _ hs _ hx => (h _ hx).riccati hs) r hr

theorem deficit_cm (hr : r ∈ Icc a b) : CM (Z U Q r) := by
  apply linear_backward (F := Z U Q) (a := a) (b := b)
    (fun _ hx => (h _ hx).deficit_continuous) _ _ r hr
  · intro l x hx
    rw [delta_congr (f := Z U Q b) (g := fun _ => 0) l hx (fun _ hy => (h _ hy).deficit_end),delta_zero]
  · intro s hs
    have hu := Ioo_subset_Icc_self hs
    have h₁ := (h 1 zero_lt_one).radius hu
    have h₂ := (h 1 zero_lt_one).speed s hs
    have hm := h.bernstein hu
    refine ⟨fun y => 2*v s*M U Q s y + 4/s, ⟨?_,?_⟩,4/s,by positivity,
      fun _ hy => (h _ hy).deficit_ode hs⟩
    · intro y hy
      have hp := hm.1 y hy
      positivity
    · intro t l
      have hi : Rising (l.length+1) (M U Q s) := fun h u _ => hm.2 h u
      exact ((hi.scale (show 0 ≤ 2*v s by positivity)).add (Rising.const _ (4/s)))
        t l l.length.lt_succ_self

theorem flux_cm (hr : r ∈ Icc a b) : CM (Q r) := by
  apply linear_forward (F := Q) (a := a) (b := b) (fun _ hx => (h _ hx).cQ) _ _ r hr
  · intro l x hx
    rw [delta_congr (g := fun _ => 1) l hx (fun _ hy => (h _ hy).start)]
    exact CM.const zero_le_one l x hx
  · intro s hs
    have hm := h.bernstein (Ioo_subset_Icc_self hs)
    have hv := (h 1 zero_lt_one).speed s hs
    refine ⟨fun y => v s * M U Q s y, ⟨fun _ hy => mul_nonneg hv (hm.1 _ hy),?_⟩,
      fun _ hy => (h _ hy).flux_ode hs⟩
    intro t l
    have hi : Rising (l.length+1) (M U Q s) := fun h u _ => hm.2 h u
    exact hi.scale hv t l l.length.lt_succ_self

theorem kernel_cm (hr : r ∈ Icc a b) : CM (kernel U Q r) :=
  (((h.flux_cm hr).mul (h.flux_cm hr)).mul (h.deficit_cm hr)).scale (by positivity)

end Family

end HawkingRadiation.Heat
