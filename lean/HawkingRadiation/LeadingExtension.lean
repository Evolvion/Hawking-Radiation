import HawkingRadiation.LeadingLeft

/-!
# Attaching an arbitrary positive right Neumann value

At the joining radius d, prescribe unit flux and field m. Volterra
iteration gives a positive pair back to a. For the family indexed by
energy x, only the terminal function x m(x) needs to be Bernstein to
deduce complete monotonicity of the transmitted flux.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Heat Heat.Volterra
open HawkingRadiation.Uniform.Weyl (Segment leftU leftQ)

structure Extension (a d : ℝ) (v : ℝ → ℝ) (x m : ℝ) (u q : ℝ → ℝ) : Prop where
  cu : ContinuousOn u (Icc a d)
  cq : ContinuousOn q (Icc a d)
  pu : ∀ r ∈ Icc a d, 0 < u r
  pq : ∀ r ∈ Icc a d, 0 < q r
  du : ∀ r ∈ Ioo a d, HasDerivAt u (-(v r*q r/r^2)) r
  dq : ∀ r ∈ Ioo a d, HasDerivAt q (-(x*v r*r^2*u r)) r
  eu : u d = m
  eq : q d = 1

variable {a d r x m : ℝ} {v u q R : ℝ → ℝ}

theorem extend (s : Segment a d v) (hv : ∀ r ∈ Icc a d, 0 ≤ v r) (hx : 0 < x)
    (hm : 0 < m) : ∃ U Q, Extension a d v x m U Q := by
  let L := fun r => (projIcc a d s.order r).val
  have hr (r : ℝ) : L r ∈ Icc a d := (projIcc a d s.order r).property
  have hc : Continuous L := continuous_subtype_val.comp continuous_projIcc
  have hu : Continuous (v ∘ L) := s.cont.comp_continuous hc hr
  let P : Coeff := fun _ r => v (L r) / L r ^ 2
  let T : Coeff := fun _ r => x * v (L r) * L r ^ 2
  have hP : Continuous (Function.uncurry P) := (hu.comp continuous_snd).div
    ((hc.comp continuous_snd).pow 2) (fun p => (sq_pos_of_pos (s.left.trans_le (hr p.2).1)).ne')
  have hT : Continuous (Function.uncurry T) :=
    (continuous_const.mul (hu.comp continuous_snd)).mul ((hc.comp continuous_snd).pow 2)
  obtain ⟨C,D,h⟩ := exists_bounds (a := a) (b := d) hm zero_lt_one hP hT
    (fun _ _ r _ => div_nonneg (hv _ (hr r)) (sq_nonneg _))
    (fun _ _ r _ => mul_nonneg (mul_nonneg hx.le (hv _ (hr r))) (sq_nonneg _))
  have hz : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hs : MapsTo (fun r => ((0:ℝ),r)) (Icc a d) (rect a d) := fun _ hr => ⟨hz,hr⟩
  have he (r : ℝ) (hr : r ∈ Ioo a d) : L r = r := by
    simp [L,projIcc_of_mem s.order (Ioo_subset_Icc_self hr)]
  refine ⟨sol d m 1 P T 0,sol d 1 m T P 0,
    h.sol_continuous.comp (continuous_const.prodMk continuous_id).continuousOn hs,
    h.swap.sol_continuous.comp (continuous_const.prodMk continuous_id).continuousOn hs,
    (fun _ hr => h.sol_pos hz hr),(fun _ hr => h.swap.sol_pos hz hr),?_,?_,h.terminal hz s.order,h.swap.terminal hz s.order⟩
  · intro r hr
    apply (h.derivative hz hr).congr_deriv
    unfold P
    rw [he r hr]; ring
  · intro r hr
    apply (h.swap.derivative hz hr).congr_deriv
    unfold T
    rw [he r hr]

theorem Extension.start (h : Extension a d v x m u q) (s : Segment a d v) (hx : 0 < x) :
    q a = phi a v d x + flux a v d x * m := by
  let F := fun r => phi a v r x * q r + flux a v r x * u r
  have hc : ContinuousOn F (Icc a d) :=
    ((s.cleftU x).mul h.cq).add ((s.cleftQ x).mul h.cu)
  have hd (r : ℝ) (hr : r ∈ Ioo a d) : HasDerivAt F 0 r := by
    apply (((s.dleftU x hr).fun_mul (h.dq r hr)).fun_add
      ((s.dleftQ hx hr).fun_mul (h.du r hr))).congr_deriv
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le s.order hc
    (f' := fun _ => 0) hd intervalIntegrable_const
  simpa [F,h.eu,h.eq,sub_eq_zero] using (sub_eq_zero.mp
    (show F d - F a = 0 by simpa using he.symm)).symm

def through (a d : ℝ) (v R : ℝ → ℝ) (x : ℝ) :=
  1/(phi a v d x + flux a v d x * R x)

theorem through_cm (s : Segment a d v) (hv : ∀ r ∈ Icc a d, 0 ≤ v r)
    (hR : ∀ y, 0 < y → 0 < R y) (hb : Bernstein (fun y => y * R y)) :
    CM (through a d v R) := by
  have hex (y : ℝ) : ∃ u q, 0 < y → Extension a d v y (R y) u q := by
    by_cases hy : 0 < y
    · obtain ⟨u,q,h⟩ := extend s hv hy (hR y hy)
      exact ⟨u,q,fun _ => h⟩
    exact ⟨0,0,fun h => (hy h).elim⟩
  choose U Q h using hex
  let A := fun r y => y * U y r / Q y r
  have hA : ∀ r ∈ Icc a d, Bernstein (A r) := by
    apply right_riccati
    · intro y hy
      exact (continuousOn_const.mul (h y hy).cu).div (h y hy).cq
        (fun _ hr => ((h y hy).pq _ hr).ne')
    · intro r hr y hy
      exact (div_pos (mul_pos hy ((h y hy).pu r hr)) ((h y hy).pq r hr)).le
    · exact bern_congr hb (fun y hy => by unfold A; rw [(h y hy).eu,(h y hy).eq,div_one])
    intro r hr
    have hp := s.speed r hr
    refine ⟨v r*r^2,0,v r/r^2,by positivity,le_rfl,by positivity,?_⟩
    intro y hy
    have hq := (h y hy).pq _ (Ioo_subset_Icc_self hr)
    have hr' := s.left.trans hr.1
    apply ((((h y hy).du r hr).const_mul y).fun_div ((h y hy).dq r hr) hq.ne').congr_deriv
    unfold A
    field_simp
    ring
  let F := fun r y => Q y r / Q y a
  have hF : CM (F d) := by
    apply linear_forward (F := F) (a := a) (b := d) _ _ _ d (right_mem_Icc.mpr s.order)
    · exact fun y hy => (h y hy).cq.div_const _
    · exact cm_congr (CM.const zero_le_one) (fun y hy =>
        (div_self ((h y hy).pq _ (left_mem_Icc.mpr s.order)).ne').symm)
    intro r hr
    have ht := Ioo_subset_Icc_self hr
    refine ⟨_,bern_scale (hA r ht) (mul_nonneg (hv _ ht) (sq_nonneg r)),?_⟩
    intro y hy
    apply (((h y hy).dq r hr).div_const (Q y a)).congr_deriv
    have hq := (h y hy).pq r ht
    have ha := (h y hy).pq a (left_mem_Icc.mpr s.order)
    unfold F A
    field_simp
  apply cm_congr hF
  intro y hy
  rw [through,← (h y hy).start s hy]
  unfold F
  rw [(h y hy).eq]

end HawkingRadiation.Leading
