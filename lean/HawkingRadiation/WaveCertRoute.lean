import HawkingRadiation.WaveCertSite

/-! # Uniform route bounds and total propagation error -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack HawkingRadiation.Uniform

structure Route.Bounds (r : Route) (s : Site) (x : ℝ) : Prop where
  pos : 0 < r.n
  size : r.n ≤ 128
  a : r.f.a ∈ Icc 0 (2^66)
  b : r.f.b ∈ Icc 0 (2^66)
  steps : r.core.length + s.panels.length ≤ 180
  far : r.far.length ≤ 200
  radius : 8 ≤ (r.R:ℝ)
  β : |r.f.freq x / s.charges.τ| ≤ 8
  z : r.f.freq x * r.R ∈ Icc (32:ℝ) 50
  matchAt : r.f.freq x * s.hi ≤ 4

variable {s : Site} {r : Route} {x : ℝ}

theorem Route.bounds (hc : r.check s) (hx : |x| ≤ 1) (hw : 0 < r.f.freq x)
    (ht : 0 < (s.charges.τ:ℝ)) (hi : 1 < (s.hi:ℝ)) : r.Bounds s x := by
  simp only [check,decide_eq_true_eq] at hc
  obtain ⟨hn₀,hn,ha,hA,hb,hB,hc,hf,hR,hβ,hz,hZ,hm⟩ := hc
  have hr : 8 ≤ (r.R:ℝ) := by exact_mod_cast hR
  have hp : 0 < (r.R:ℝ) := by linarith
  have he : |x * (r.f.delta:ℝ)| ≤ |(r.f.delta:ℝ)| := by
    rw [abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hx
  have hl : (↑(r.f.center - |r.f.delta|):ℝ) ≤ r.f.freq x := by
    rw [Bin.freq,Rat.cast_sub,Rat.cast_abs]
    linarith only [(abs_le.mp he).1]
  have hu : r.f.freq x ≤ (↑(r.f.center + |r.f.delta|):ℝ) := by
    rw [Bin.freq,Rat.cast_add,Rat.cast_abs]
    exact add_le_add_right (abs_le.mp he).2 _
  refine ⟨hn₀,hn,⟨ha,hA⟩,⟨hb,hB⟩,hc,hf,hr,?_,⟨?_,?_⟩,?_⟩
  · rw [abs_of_pos (div_pos hw ht),div_le_iff₀ ht]
    exact hu.trans (by exact_mod_cast hβ)
  · exact le_trans (by exact_mod_cast hz) (mul_le_mul_of_nonneg_right hl hp.le)
  · exact (mul_le_mul_of_nonneg_right hu hp.le).trans (by exact_mod_cast hZ)
  · exact (mul_le_mul_of_nonneg_right hu (zero_lt_one.trans hi).le).trans (by exact_mod_cast hm)


def Route.columnCost (r : Route) (s : Site) :=
  (1/10^15 + r.core.length*stepError) + s.panels.length*stepError

def Route.rowCost (r : Route) := 1/10^14 + r.far.length*stepError

theorem Route.Bounds.column (h : r.Bounds s x) : r.columnCost s ≤ 19/10^15 := by
  have hh : (r.core.length:ℝ) + s.panels.length ≤ 180 := by exact_mod_cast h.steps
  unfold columnCost stepError
  linarith only [hh]

theorem Route.Bounds.coreOnly (h : r.Bounds s x) :
    1/10^15 + r.core.length*stepError ≤ 1 := by
  have he := h.column
  unfold columnCost stepError at he
  unfold stepError
  linarith only [he,Nat.cast_nonneg (α := ℝ) s.panels.length]

theorem Route.Bounds.row (h : r.Bounds s x) : r.rowCost ≤ 3/10^14 := by
  have hh : (r.far.length:ℝ) ≤ 200 := by exact_mod_cast h.far
  unfold rowCost stepError
  linarith only [hh]

theorem Close.norm_le {z u : Vec} {ε : ℝ} (h : Close z u ε) :
    N u ≤ N z + ε := by
  obtain ⟨c,hc,he⟩ := h
  have hi := N_sub (c • z) (c • z - u)
  rw [sub_sub_cancel,N_mul,hc,one_mul] at hi
  exact hi.trans (add_le_add_right he _)

theorem Route.Bounds.determinant {v : ℝ → ℝ} {k t : ℝ}
    {P Q : Solution v k (Ioi t)} {C U : Vec} (h : r.Bounds s x)
    (ht : 0 < t) (hk : 0 < k) (hm : 1 < (s.hi:ℝ))
    (hw : t*k = r.f.freq x) (hg : Speed v t) (ho : Outgoing P) (hi : Incoming Q)
    (hc : Close (WaveCert.row P s.hi) C r.rowCost)
    (hu : Close (col Q s.hi) U (r.columnCost s)) :
    |‖P.W Q (t*s.hi)‖ - ‖dot C U‖| ≤ 1/10^11 := by
  have hr := N_row hg ho ht hk hm
  rw [hw] at hr
  have hC : N C ≤ 501 := hc.norm_le.trans (by linarith only [hr,h.matchAt,h.row])
  exact (match_error hi ht hm hc hu).trans ((add_le_add
    (mul_le_mul_of_nonneg_left h.row (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul hC h.column hu.nonneg (by norm_num))).trans (by norm_num))

end HawkingRadiation.WaveCert
