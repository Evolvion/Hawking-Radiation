import HawkingRadiation.ReferenceWaveLoss
import HawkingRadiation.ReferenceWaveWall

/-! # The finite denominator at the outer cut

Flux bounds the denominator from below at every frequency. In the
small-frequency disk its difference from the incoming field norm
is of strictly higher order than the temperature. This follows by
contractivity, without choosing any phase for the incident wave.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave

open Transfer Throat

variable {e : Exterior} {t α δ μ k D N : ℝ}

theorem flux_floor {z v M : ℂ} (hv : Complex.normSq v ≤ 1) (hm : 0 ≤ M.im)
    (hz : wedge z v ≤ 0) : wedge z v ^ 2 ≤ Complex.normSq (z + M*v) := by
  have hp := mul_le_of_le_one_right (Complex.normSq_nonneg (z+M*v)) hv
  have hh : Complex.normSq (z+M*v)*Complex.normSq v =
      (z.re*v.re+z.im*v.im+M.re*Complex.normSq v)^2 +
      (wedge z v - M.im*Complex.normSq v)^2 := by
    simp only [wedge,Complex.normSq_apply,Complex.add_re,Complex.add_im,
      Complex.mul_re,Complex.mul_im]
    ring
  apply le_trans _ hp
  rw [hh]
  exact (sq_le_sq.mpr (by
    rw [abs_of_nonpos hz,abs_of_nonpos (sub_nonpos.mpr
      (hz.trans (mul_nonneg hm (Complex.normSq_nonneg _))))]
    linarith [mul_nonneg hm (Complex.normSq_nonneg v)])).trans
    (le_add_of_nonneg_left (sq_nonneg _))

def C := 144*wallBound (1/2) + 4

theorem C_ge : 4 ≤ C := by
  unfold C wallBound
  exact le_add_of_nonneg_left (by positivity)

theorem C_pos : 0 < C := lt_of_lt_of_le (by norm_num) C_ge

namespace AtCut
variable (w : AtCut e t k D N)

def z := w.Q.field (t*12)
def v := w.Q.velocity (t*12)
def M := w.P.M (t*12)
def d := Complex.normSq (w.z + w.M*w.v)
def L := Complex.normSq w.z

variable (h : Profile e t α δ μ) (hk : 0 < k) (hN : N ∈ Ioc (0:ℝ) 2)
include h

theorem contracts : Contractive w.z w.v := w.incoming.contracts h.time h.wall

theorem area : wedge w.z w.v = -(1/12)^2 := by
  have ht := h.time
  rw [z,v,w.incoming.area ht h.wall]
  field_simp

theorem imag : w.M.im = (k*(t*12))^2*N := by
  rw [M,w.outgoing.M_im h.time.le h.wall,w.density]

theorem expansion : w.d - w.L =
    2*w.M.re*(w.z.re*w.v.re+w.z.im*w.v.im) +
      Complex.normSq w.M*Complex.normSq w.v + 2*k^2*t^2*N := by
  have he := normSq_identity 1 w.M w.z w.v
  rw [one_mul,w.area h,show wedge 1 w.M = w.M.im by simp [wedge],w.imag h] at he
  rw [d,he,L]
  simp only [rowNorm,Complex.normSq_apply,Complex.one_re,Complex.one_im]
  ring

include hN

theorem floor : 1/20736 ≤ w.d := by
  have hm : 0 ≤ w.M.im := by
    rw [w.imag h]
    exact mul_nonneg (sq_nonneg _) hN.1.le
  have he := flux_floor (w.contracts h).rows.2 hm (by rw [w.area h]; norm_num)
  rw [w.area h] at he
  exact (by norm_num : (1:ℝ)/20736 = (-(1/12:ℝ)^2)^2).trans_le he

include hk

omit hN in
theorem formula : D = N / w.d := by
  refine w.spectrum.symm.trans ?_
  rw [w.outgoing.wall_eq h.time hk h.wall,w.density]
  rfl

include w in
theorem power : D ∈ Ioc (0:ℝ) 41472 := by
  have hp := w.floor h hN
  have hd : 0 < w.d := by linarith
  simp only [w.formula h hk]
  exact ⟨div_pos hN.1 hd,(div_le_iff₀ hd).mpr (by linarith [hN.2])⟩

theorem difference : (D-N)/t = D*((1-w.d)/t) := by
  have hp := w.floor h hN
  have hd : 0 < w.d := by linarith
  simp only [w.formula h hk]
  field_simp

omit hN in
theorem impedance (hc : k*t ≤ 1/24) :
    Complex.normSq w.M ≤ (C-4)*(k*t)^2 ∧ |w.M.re| ≤ C*k*t := by
  have ht := h.time
  have ha : t*12 ≤ 1/2/k := (le_div_iff₀ hk).mpr (by linarith)
  have he := w.outgoing.impedance_bound w.reflect (thermal_speed e ht) hk h.wall ha
    (by norm_num : (0:ℝ) < 1/2) (fun _ hx => h.half hx.1) (mul_div_cancel₀ _ hk.ne')
  have hh : Complex.normSq w.M ≤ (C-4)*(k*t)^2 := he.trans_eq (by unfold C; ring)
  refine ⟨hh,(Complex.abs_re_le_norm _).trans ?_⟩
  have hp := C_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [← Complex.normSq_eq_norm_sq]
  exact hh.trans ((mul_le_mul_of_nonneg_right
    (show C-4 ≤ C^2 by nlinarith [C_ge]) (sq_nonneg (k*t))).trans_eq (by ring))

theorem error (hc : k*t ≤ 1/24) :
    |(w.d-w.L)/t| ≤ 2*C*k*√(1-w.L) + C*k^2*t := by
  have ht := h.time
  have hm := w.impedance h hk hc
  have hv := (w.contracts h).rows.2
  have hx := (w.contracts h).cross
  have hn := hN.1
  have hp := C_pos
  rw [abs_div,abs_of_pos ht,div_le_iff₀ ht,w.expansion h]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg w.M) (Complex.normSq_nonneg w.v)),
    abs_of_nonneg (by positivity : 0 ≤ 2*k^2*t^2*N)]
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hm.2 (by norm_num : (0:ℝ) ≤ 2))
    hx (abs_nonneg _) (by positivity)
  have hf := (mul_le_of_le_one_right (Complex.normSq_nonneg _) hv).trans hm.1
  unfold L
  linarith only [he,hf,mul_le_mul_of_nonneg_left hN.2 (show 0 ≤ 2*k^2*t^2 by positivity)]

end AtCut

def frequencyBound (α k : ℝ) :=
  41472 * (lossBound α k + 2*C*k + C*k^2) + 41474 * 24*k

theorem cost_bound (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
    (hN : N ∈ Ioc (0:ℝ) 2) (ht : t ≤ 1) :
    |(D-N)/t| ≤ frequencyBound α k := by
  have hp := h.time
  have hd := w.power h hk hN
  have hc := C_pos
  have hl : 0 ≤ lossBound α k := by
    have ha := h.positive
    unfold lossBound majorant
    positivity
  unfold frequencyBound
  rcases le_total (k*t) (1/24) with hem | hem
  · have hh := w.error h hk hN hem
    have he : √(1-w.L) ≤ 1 := Real.sqrt_le_one.mpr (sub_le_self _ (Complex.normSq_nonneg _))
    have hu := loss_bound h w.incoming hk ht
    change |(1-w.L)/t| ≤ _ at hu
    have hv : |(1-w.d)/t| ≤ lossBound α k + 2*C*k + C*k^2 := by
      rw [show (1-w.d)/t = (1-w.L)/t - (w.d-w.L)/t by ring]
      refine (abs_sub _ _).trans ?_
      linarith only [hu,hh,mul_le_of_le_one_right (show 0 ≤ 2*C*k by positivity) he,
        mul_le_of_le_one_right (show 0 ≤ C*k^2 by positivity) ht]
    rw [w.difference h hk hN,abs_mul,abs_of_pos hd.1]
    exact (mul_le_mul hd.2 hv (abs_nonneg _) (by norm_num)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hb : |D-N| ≤ 41474 := by
      rw [abs_le]
      constructor <;> linarith [hd.1,hd.2,hN.1,hN.2]
    rw [abs_div,abs_of_pos hp]
    exact (show |D-N|/t ≤ 41474*24*k from (div_le_iff₀ hp).mpr (by linarith)).trans
      (le_add_of_nonneg_left (by positivity))

theorem frequency_integrable (α : ℝ) :
    IntegrableOn (fun k => frequencyBound α k * weight k) (Ioi 0) := by
  have he : (fun k => frequencyBound α k * weight k) =
      fun k => (41472*160/α)*weight k +
        (41472*(320*linear α/α+2*C)+41474*24)*(k^1*weight k) +
        (41472*(69120*(edge α)^2+160*(linear α)^2/α+C))*(k^2*weight k) := by
    funext k
    unfold frequencyBound lossBound majorant
    ring
  rw [he]
  exact ((weight_integrable.const_mul _).add ((weight_moment 1).const_mul _)).add
    ((weight_moment 2).const_mul _)

end HawkingRadiation.ReferenceWave
