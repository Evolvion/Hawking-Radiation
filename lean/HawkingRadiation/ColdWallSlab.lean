import HawkingRadiation.ColdWallWitness

/-! # Propagation through one constant-speed interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall.Slab
open Transfer Weyl

open ColdBox
variable {g : ℝ → ℝ} {a l A h₁ h r R K k t u v z p : ℝ}

def arc (r K h b c x : ℝ) :=
  b*cos (K*(x-r)/h)+c*sin (K*(x-r)/h)

def turn (r K h b c x : ℝ) :=
  -b*sin (K*(x-r)/h)+c*cos (K*(x-r)/h)

theorem darc (r K h b c x : ℝ) :
    HasDerivAt (arc r K h b c) (K*turn r K h b c x/h) x := by
  have hd := (((hasDerivAt_id' x).sub_const r).const_mul K).div_const h
  refine ((hd.cos.const_mul b).fun_add (hd.sin.const_mul c)).congr_deriv ?_
  unfold turn
  ring

theorem dturn (r K h b c x : ℝ) :
    HasDerivAt (turn r K h b c) (-(K*arc r K h b c x)/h) x := by
  have hd := (((hasDerivAt_id' x).sub_const r).const_mul K).div_const h
  refine ((hd.sin.const_mul (-b)).fun_add (hd.cos.const_mul c)).congr_deriv ?_
  unfold arc
  ring

def solution (r b c : ℝ) (hK : 0 < K) (hh : 0 < h) :
    Wave (fun _ => h) K (Ioi 0) where
  u x := arc r K h b c x/x
  v x := turn r K h b c x/x - h*arc r K h b c x/(K*x^2)
  du := by
    intro x hx
    have hp : 0 < x := hx
    refine ((darc r K h b c x).fun_div (hasDerivAt_id' x) hp.ne').congr_deriv ?_
    field_simp
  dflux := by
    intro x hx
    have hp : 0 < x := hx
    have hd := ((hasDerivAt_id' x).fun_mul (dturn r K h b c x)).fun_sub
      (((darc r K h b c x).const_mul h).div_const K)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [lt_mem_nhds hp] with y hy
      field_simp
    · field_simp
      ring

def propagate (r u v : ℝ) (hK : 0 < K) (hh : 0 < h) :=
  solution r (r*u) (r*v+h*u/K) hK hh

variable (hK : 0 < K) (hh : 0 < h)

theorem at_start (hr : 0 < r) (u v : ℝ) :
    (propagate r u v hK hh).u r = u ∧ (propagate r u v hK hh).v r = v := by
  simp [propagate,solution,arc,turn]
  constructor <;> field_simp
  ring

theorem at_end (hr : 0 ≤ r) (hrR : r < R) (u v : ℝ) :
    (propagate r u v hK hh).u R = stepU r R K h u v ∧
    (propagate r u v hK hh).v R = stepV r R K h u v := by
  have hp := hr.trans_lt hrR
  have hd := sub_pos.mpr hrR
  simp only [propagate,solution,arc,turn,stepU,stepV]
  constructor <;> field_simp <;> ring

def companion (l : ℝ) (hK : 0 < K) (hh : 0 < h) :=
  solution l (-(1/h)) 0 hK hh

theorem companion_end (hR : 0 < R) (l : ℝ) :
    (companion l hK hh).u R = startZ l R K h ∧
    (companion l hK hh).v R = startP l R K h := by
  simp only [companion,solution,arc,turn,startZ,startP]
  constructor <;> field_simp <;> ring

theorem companion_det (hR : 0 < R) (l : ℝ) :
    (propagate l 1 0 hK hh).wronskian (companion l hK hh) R = 1/K := by
  simp only [Wave.wronskian,companion,propagate,solution,arc,turn]
  field_simp
  have he := sin_sq_add_cos_sq (K*(R-l)/h)
  linear_combination K*h*R * he

end HawkingRadiation.Uniform.ColdWall.Slab
