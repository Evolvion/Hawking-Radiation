import HawkingRadiation.ColdWallPrimitive

/-! # Certified phase and field bounds across any finite sequence of slabs -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall.Slab
open Transfer Weyl

open ColdBox
variable {g : ℝ → ℝ} {a l A h₁ h r R K k t u v z p : ℝ}

variable {w : Wave g k (Ioi t)}

theorem next_trace (hg : Speed g t) (hk : 0 < k) (hle : k ≤ K) (ha : t < a)
    (ht : Trace w a h₁ K r u v z p) (hrR : r < R) (hh : 0 < h)
    (hf : ∀ x ∈ Icc r R, h ≤ g x) (hd : K*(R-r)/h ≤ 2.81)
    (hu : 0 < stepU r R K h u v) :
    Trace w a h₁ K R (stepU r R K h u v) (stepV r R K h u v)
      (stepU r R K h z p) (stepV r R K h z p) := by
  have hp := hg.radius_pos ha
  have hr := hp.trans_le ht.le
  have hR := hr.trans hrR
  have hK := hk.trans_le hle
  let y := propagate r u v hK hh
  let Z := propagate r z p hK hh
  have hy (x : ℝ) (hx : x ∈ Icc r R) : 0 < y.u x :=
    propagate_pos hK hh hr.le hrR ht.floor hd hu hx (hr.trans_le hx.1)
  have he : y.u r = u ∧ y.v r = v := at_start hK hh hr u v
  have he' : Z.u r = z ∧ Z.v r = p := at_start hK hh hr z p
  have hcmp := compare hg hk hle hh (ha.trans_le ht.le) hrR.le hf
    (show ahead w r (y.u r) (y.v r) by rw [he.1,he.2]; exact ht.matchAt) hy
    (he.2.trans_le ht.sign)
  have hz : y.wronskian Z r = 1/K := by
    rw [Wave.wronskian,he.1,he.2,he'.1,he'.2]
    exact ht.det
  have hj := primitive hg hK hh (ha.trans_le ht.le) hrR.le hf hcmp hy hz
  have haR := ht.le.trans hrR.le
  have hpos : ∀ x ∈ Icc a R, 0 < w.u x := by
    intro x hx
    rcases le_total x r with h₀ | h₀
    · exact ht.positive x ⟨hx.1,h₀⟩
    · exact (hy x ⟨h₀,hx.2⟩).trans_le (hcmp x ⟨h₀,hx.2⟩).1
  rw [← (at_end hK hh hr.le hrR u v).1,← (at_end hK hh hr.le hrR u v).2,
    ← (at_end hK hh hr.le hrR z p).1,← (at_end hK hh hr.le hrR z p).2]
  refine ⟨haR,hpos,hy R (right_mem_Icc.mpr hrR.le),
    velocity hK le_rfl hr hrR.le (fun _ _ => hh) (he.2.trans_le ht.sign)
      (fun x hx => (hy x hx).le),hcmp R (right_mem_Icc.mpr hrR.le),
    (y.wronskian_eq Z (convex_Ioi 0) Subset.rfl hR hr).trans hz,?_⟩
  have hc := Reflecting.kernel_continuous hg ha hpos
  have hi := (hc.mono (Icc_subset_Icc_right hrR.le)).intervalIntegrable_of_Icc ht.le (μ := volume)
  have hi' := (hc.mono (Icc_subset_Icc_left ht.le)).intervalIntegrable_of_Icc hrR.le (μ := volume)
  change _ ≤ 1/h₁+a*(Z.u R/y.u R)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi hi']
  rw [he'.1,he.1] at hj
  linarith only [ht.offset,mul_le_mul_of_nonneg_left hj hp.le]

theorem reflection (hg : Speed g t) (hk : 0 < k) (hle : k ≤ K) (hw : Reflecting w a)
    (ha : t < a) (hl : 0 ≤ l) (hla : l ≤ a) (haA : a ≤ A)
    (hc : Chain g a l A K h₁ R u v z p) :
    Trace w a h₁ K R u v z p := by
  induction hc with
  | first hA hlR hh hf hd hu =>
    exact first_trace hg hk hle hw ha hl hla (haA.trans hA) hlR hh hf hd hu
  | next _ hr hh hf hd hu ih => exact next_trace hg hk hle ha ih hr hh hf hd hu

theorem phase_nonneg (hg : Speed g t) (hk : 0 < k) (ha : t < a) (haR : a ≤ R)
    (w : Wave g k (Ioi t)) : 0 ≤ θ w a R := by
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg haR ?_)
  intro x hx
  have hp := hg.pos (ha.trans_le hx.1)
  unfold kernel
  positivity

theorem phase {T : ℝ} (hg : Speed g t) (hk : 0 < k) (ha : t < a)
    (hla : l ≤ a) (haA : a ≤ A) (ht : Trace w a h₁ K R u v z p)
    (hT : 1/h₁+max (l*z/u) (A*z/u) ≤ T) : θ w a R ∈ Icc 0 (k*a*T) := by
  have hp := hg.radius_pos ha
  have hm : a*(z/u) ≤ max (l*z/u) (A*z/u) := by
    simp only [mul_div_assoc]
    rcases le_total (z/u) 0 with hz | hz
    · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hla hz)
    · exact le_max_of_le_right (mul_le_mul_of_nonneg_right haA hz)
  have he := ht.offset.trans ((add_le_add_right hm _).trans hT)
  refine ⟨phase_nonneg hg hk ha ht.le w,?_⟩
  rw [θ,show k*a^2 = k*a*a by ring,mul_assoc]
  exact mul_le_mul_of_nonneg_left he (by positivity)

end HawkingRadiation.Uniform.ColdWall.Slab
