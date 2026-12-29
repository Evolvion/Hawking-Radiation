import HawkingRadiation.LeadingRiccati
import HawkingRadiation.ImpedanceLeft

/-!
# The normalized left mode and the Dirichlet subtraction

The physical representation may choose a different decaying solution
at every observation radius. The initial value is common. Integrating a
single Wronskian identity then identifies the left Dirichlet contribution.
-/

open Filter Real Set MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat
open HawkingRadiation.Uniform.Weyl (Segment leftU leftQ leftU_start leftQ_start)

def phi (a : ℝ) (v : ℝ → ℝ) (r x : ℝ) := leftU v a x r
def flux (a : ℝ) (v : ℝ → ℝ) (r x : ℝ) := leftQ v a x r
def load (a : ℝ) (v : ℝ → ℝ) (r x : ℝ) := flux a v r x / phi a v r x

def TrueDiagonal (a : ℝ) (v : ℝ → ℝ) (G : ℝ → ℝ → ℝ) : Prop :=
  ∀ r, a ≤ r → ∀ x, 0 < x → ∃ U Q, Decaying a v U Q x ∧ U a = G a x ∧
    U r * phi a v r x = G r x

variable {a b d r x : ℝ} {v U Q : ℝ → ℝ} {G : ℝ → ℝ → ℝ}

@[simp] theorem phi_start (a : ℝ) (v : ℝ → ℝ) (x : ℝ) : phi a v a x = 1 :=
  leftU_start v a x

@[simp] theorem flux_start (a : ℝ) (v : ℝ → ℝ) (x : ℝ) : flux a v a x = 0 :=
  leftQ_start v a x

theorem phi_positive (s : Segment a d v) (hr : r ∈ Icc a d) (hx : 0 < x) :
    0 < phi a v r x := zero_lt_one.trans_le (s.left_positive hx hr).1

theorem phi_mono (s : Segment a d v) (hx : 0 < x) :
    MonotoneOn (fun r => phi a v r x) (Icc a d) := by
  apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (s.cleftU x)
  · rw [interior_Icc]
    exact fun _ hr => (s.dleftU x hr).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]
    intro r hr
    rw [(s.dleftU x hr).deriv]
    exact div_nonneg (mul_nonneg (s.speed r hr)
      (s.left_positive hx (Ioo_subset_Icc_self hr)).2) (sq_nonneg _)

theorem load_bernstein (s : Segment a d v) (hr : r ∈ Icc a d) :
    Bernstein (load a v r) := by
  apply left_riccati (F := load a v) (a := a) (b := d) _ _ _ _ r hr
  · intro y hy
    exact (s.cleftQ y).div (s.cleftU y) (fun _ hz => (phi_positive s hz hy).ne')
  · intro u hu y hy
    exact div_nonneg (s.left_positive hy hu).2 (phi_positive s hu hy).le
  · intro y _
    simp [load]
  intro u hu
  have hp := s.speed u hu
  refine ⟨v u/u^2,v u*u^2,by positivity,by positivity,?_⟩
  intro y hy
  have hn := (phi_positive s (Ioo_subset_Icc_self hu) hy).ne'
  apply ((s.dleftQ hy hu).fun_div (s.dleftU y hu) hn).congr_deriv
  unfold load flux phi
  unfold phi at hn
  have hr' := s.left.trans hu.1
  field_simp

theorem quotient_cm (s : Segment a d v) (hb : b ∈ Icc a d) :
    CM (fun x => phi a v b x / phi a v d x) := by
  apply linear_backward (F := fun r x => phi a v r x / phi a v d x)
    (a := a) (b := d) _ _ _ b hb
  · exact fun y _ => (s.cleftU y).div_const _
  · exact cm_congr (CM.const zero_le_one) (fun _ hy =>
      (div_self (phi_positive s (right_mem_Icc.mpr s.order) hy).ne').symm)
  intro r hr
  have hs := s.speed r hr
  have hr' := Ioo_subset_Icc_self hr
  refine ⟨_,bern_scale (load_bernstein s hr') (show 0 ≤ v r/r^2 by positivity),
    0,le_rfl,?_⟩
  intro y hy
  apply ((s.dleftU y hr).div_const (phi a v d y)).congr_deriv
  have h₁ := s.left.trans hr.1
  have h₂ := phi_positive s hr' hy
  have h₃ := phi_positive s (right_mem_Icc.mpr s.order) hy
  unfold load flux phi
  unfold phi at h₂ h₃
  field_simp
  ring

theorem ratio_cm (s : Segment a d v) (hb : b ∈ Icc a d) :
    CM (fun x => (phi a v b x / phi a v d x)^2) := by
  simp only [sq]
  exact (quotient_cm s hb).mul (quotient_cm s hb)

theorem delay_cm (s : Segment a d v) : CM (delay (phi a v) d) := by
  unfold delay
  simpa only [phi_start] using ratio_cm s (left_mem_Icc.mpr s.order)

theorem left_right (s : Segment a d v) (h : Decaying a v U Q x)
    (hb : b ∈ Icc a d) :
    phi a v b x * Q b + flux a v b x * U b = 1 := by
  let F := fun r => phi a v r x * Q r + flux a v r x * U r
  have hc : ContinuousOn F (Icc a b) :=
    (((s.cleftU x).mul (h.cQ.mono Icc_subset_Ici_self)).add
      ((s.cleftQ x).mul (h.cU.mono Icc_subset_Ici_self))).mono (Icc_subset_Icc_right hb.2)
  have hd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F 0 r := by
    have hu := Ioo_subset_Ioo_right hb.2 hr
    apply (((s.dleftU x hu).fun_mul (h.dQ r hr.1)).fun_add
      ((s.dleftQ h.energy hu).fun_mul (h.dU r hr.1))).congr_deriv
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1 hc
    (f' := fun _ => 0) hd intervalIntegrable_const
  simpa [F,h.start,sub_eq_zero] using he.symm



private def resistance (a : ℝ) (v : ℝ → ℝ) (r x : ℝ) :=
  v r/r^2 * (1/phi a v r x)^2

private theorem continuous_resistance (s : Segment a d v) (hx : 0 < x) :
    ContinuousOn (fun r => resistance a v r x) (Icc a d) :=
  (s.cont.div (continuousOn_id.pow 2) (fun _ hr => (sq_pos_of_pos
    (s.left.trans_le hr.1)).ne')).mul ((continuousOn_const.div (s.cleftU x)
    (fun _ hr => (phi_positive s hr hx).ne')).pow 2)

private theorem integrated (s : Segment a d v) (hg : TrueDiagonal a v G)
    (hb : b ∈ Icc a d) (hx : 0 < x) :
    (∫ r in a..b, resistance a v r x) = G a x - G b x / (phi a v b x)^2 := by
  obtain ⟨U,Q,h,h₀,h₁⟩ := hg b hb.1 x hx
  let F := fun r => -(U r / phi a v r x)
  have hc : ContinuousOn F (Icc a b) := ((h.cU.mono Icc_subset_Ici_self).div
    ((s.cleftU x).mono (Icc_subset_Icc_right hb.2))
    (fun _ hr => (phi_positive s (Icc_subset_Icc_right hb.2 hr) hx).ne')).neg
  have hd (r : ℝ) (hr : r ∈ Ioo a b) : HasDerivAt F (resistance a v r x) r := by
    have hu := Ioo_subset_Ioo_right hb.2 hr
    have hs := Ioo_subset_Icc_self hu
    have hφ := phi_positive s hs hx
    have hr' := s.left.trans hr.1
    have he := left_right s h hs
    apply ((h.dU r hr.1).fun_div (s.dleftU x hu) hφ.ne').neg.congr_deriv
    unfold resistance
    unfold phi flux at *
    field_simp
    linear_combination v r * he
  have hi := ((continuous_resistance s hx).mono
    (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1 (μ := volume)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb.1 hc
    hd hi]
  unfold F
  rw [phi_start,h₀,← h₁]
  have hp := phi_positive s hb hx
  field_simp
  ring

theorem subtracted_cm (s : Segment a d v) (hg : TrueDiagonal a v G)
    (hv : ∀ r ∈ Icc a d, 0 ≤ v r) (hb : b ∈ Icc a d) :
    CM (fun x => G b x - residual (phi a v) G b d x) := by
  let F := fun r x => v r/r^2 * (phi a v b x / phi a v r x)^2
  have he (r x : ℝ) : F r x = (phi a v b x)^2 * resistance a v r x := by
    unfold F resistance; ring
  have hc (x : ℝ) (hx : 0 < x) : ContinuousOn (fun r => F r x) (Icc b d) := by
    simp_rw [he]
    exact continuousOn_const.mul ((continuous_resistance s hx).mono (Icc_subset_Icc_left hb.1))
  have hs : CM (fun x => ∫ r in b..d, F r x) := by
    intro l x hx
    rw [delta_integral (F := F) hb.2 hc l hx]
    apply intervalIntegral.integral_nonneg hb.2
    intro r hr
    have ht := Icc_subset_Icc_left hb.1 hr
    have hseg : Segment a r v :=
      ⟨s.left,ht.1,s.cont.mono (Icc_subset_Icc_right hr.2),
        fun z hz => s.speed z (Ioo_subset_Ioo_right hr.2 hz)⟩
    exact (ratio_cm hseg ⟨hb.1,hr.1⟩ |>.scale (div_nonneg (hv r ht) (sq_nonneg r))) l x hx
  refine cm_congr hs ?_
  intro x hx
  have hi := ((continuous_resistance s hx).mono
    (Icc_subset_Icc_right hb.2)).intervalIntegrable_of_Icc hb.1 (μ := volume)
  have hj := ((continuous_resistance s hx).mono
    (Icc_subset_Icc_left hb.1)).intervalIntegrable_of_Icc hb.2 (μ := volume)
  have h := intervalIntegral.integral_add_adjacent_intervals hi hj
  rw [integrated s hg hb hx,integrated s hg (right_mem_Icc.mpr s.order) hx] at h
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul,eq_sub_of_add_eq' h,residual]
  have h₀ := phi_positive s hb hx
  have h₁ := phi_positive s (right_mem_Icc.mpr s.order) hx
  field_simp
  ring

end HawkingRadiation.Leading
