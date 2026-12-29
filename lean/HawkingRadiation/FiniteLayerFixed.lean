import HawkingRadiation.FiniteLayerFixedRate

/-! # Existence and uniqueness of finite smooth layer profiles

Apply the contraction theorem to continuous charge profiles valued in
the closed admissible interval. Projection to the radial interval gives
a continuous solution on the whole line.
-/

open Filter Set Real MeasureTheory
open scoped NNReal
noncomputable section

namespace HawkingRadiation.FiniteLayer.Data

namespace Fixed

abbrev Profile (p : Data) := C(Icc (1:ℝ) p.R, Icc (0:ℝ) (99/100))

variable {p : Data} {B : ℝ → ℝ} {r : ℝ}

def extend (f : Profile p) (x : ℝ) : ℝ :=
  f (projIcc 1 p.R p.R_gt.le x)

theorem extend_cont (f : Profile p) : Continuous (extend f) :=
  continuous_subtype_val.comp (f.continuous.comp continuous_projIcc)

theorem extend_range (f : Profile p) (x : ℝ) :
    extend f x ∈ Icc (0:ℝ) (99/100) :=
  (f _).property

theorem extend_eq (f : Profile p) (hr : r ∈ Icc 1 p.R) :
    extend f r = f ⟨r,hr⟩ := by
  rw [extend,projIcc_of_mem _ hr]

def step (f : Profile p) : Profile p :=
  ⟨fun x => ⟨p.update (extend f) x,update_range (extend_cont f)
    (fun y _ => extend_range f y) x.property⟩,
    (update_cont p (extend_cont f)).domRestrict.subtype_mk _⟩

theorem contraction (p : Data) : ContractingWith (rate p) (step (p := p)) := by
  refine ⟨NNReal.coe_lt_coe.mp p.small, LipschitzWith.of_dist_le_mul (fun f g => ?_)⟩
  have : Nonempty (Icc (1:ℝ) p.R) := ⟨⟨1,left_mem_Icc.mpr p.R_gt.le⟩⟩
  rw [ContinuousMap.dist_le_iff_of_nonempty]
  intro x
  rw [Subtype.dist_eq,Real.dist_eq]
  refine update_diff (extend_cont f) (extend_cont g) dist_nonneg ?_ x.property
  intro y _
  rw [← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (f := f) (g := g) (projIcc 1 p.R p.R_gt.le y)

theorem solves_of_fixed {f : Profile p} (hf : Function.IsFixedPt step f) :
    p.Solves (extend f) := by
  refine ⟨extend_cont f,?_,fun x _ => extend_range f x⟩
  intro r _
  rw [update_project p (extend_cont f) r]
  exact congrArg (fun z : Profile p => (z (projIcc 1 p.R p.R_gt.le r) : ℝ)) hf.symm

def restrict (hB : p.Solves B) : Profile p :=
  ⟨fun x => ⟨B x,hB.bounds _ x.property.1⟩,
    (hB.cont.comp continuous_subtype_val).subtype_mk _⟩

theorem restrict_eq (hB : p.Solves B) : EqOn (extend (restrict hB)) B (Icc 1 p.R) := by
  intro x hx
  rw [extend_eq _ hx]
  rfl

theorem fixed_of_solves (hB : p.Solves B) : Function.IsFixedPt step (restrict hB) := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact (update_congr (restrict_eq hB) x.property).trans
    (hB.fixed _ (zero_lt_one.trans_le x.property.1)).symm

theorem solution_eq (hB : p.Solves B) (hr : 0 < r) :
    B r = extend (restrict hB) r := by
  rw [hB.fixed r hr,(solves_of_fixed (fixed_of_solves hB)).fixed r hr,
    update_project p hB.cont r,update_project p (extend_cont (restrict hB)) r]
  exact (update_congr (restrict_eq hB) (projIcc 1 p.R p.R_gt.le r).property).symm

end Fixed

open HawkingRadiation.FiniteLayer.Data.Fixed

theorem exists_solution (p : Data) : ∃ B, p.Solves B := by
  have : Nonempty (Profile p) :=
    ⟨ContinuousMap.const _ ⟨0,by norm_num⟩⟩
  exact ⟨_,solves_of_fixed (contraction p).fixedPoint_isFixedPt⟩

theorem Solves.unique {p : Data} {B C : ℝ → ℝ} (hb : p.Solves B) (hc : p.Solves C)
    {r : ℝ} (hr : 0 < r) : B r = C r := by
  have h := (contraction p).fixedPoint_unique' (fixed_of_solves hb) (fixed_of_solves hc)
  rw [solution_eq hb hr,solution_eq hc hr,h]

end HawkingRadiation.FiniteLayer.Data
