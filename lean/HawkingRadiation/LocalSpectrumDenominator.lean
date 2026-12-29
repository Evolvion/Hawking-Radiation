import HawkingRadiation.LocalSpectrumProduct
import HawkingRadiation.LocalSpectrumWall

/-! # The loss measured at a fixed wall

At a moving positive frequency the impedance is of order t. Its real
cross term gains a factor of the square root of the incoming loss.
Thus the spherical correction and the incoming correction determine
each other, whenever either has a finite limit.
-/

open Filter Real Set
open scoped Topology
noncomputable section

namespace HawkingRadiation
namespace LocalSpectrum
open HawkingRadiation.Uniform Transfer FixedWall

def N (e : Exterior) := actual e (horizonScale e) 60

structure Packet (e : Exterior) (k : ℝ) where
  outgoing : Solution (thermal e (horizonScale e)) k (Ioi (horizonScale e))
  incoming : Solution (thermal e (horizonScale e)) k (Ioi (horizonScale e))
  wall : Wave (thermal e (horizonScale e)) k (Ioi (horizonScale e))
  out : Outgoing outgoing
  inc : Incoming incoming
  ref : Reflecting wall (horizonScale e*60)
  positive : 0 < k
  value : exteriorSpectrum e k = outgoing.D incoming (horizonScale e*60)
  density : N e k = outgoing.N (horizonScale e*60)

namespace Packet

variable {e : Exterior} {k : ℝ}

theorem exists_packet (e : Exterior) (hk : 0 < k) : Nonempty (Packet e k) := by
  obtain ⟨P,Q,w,hp,hq,hw,hd,hn⟩ := actual_waves e (t := horizonScale e)
    (by unfold horizonScale; field_simp) (by norm_num : (1:ℝ) < 60) hk
  exact ⟨⟨P,Q,w,hp,hq,hw,hk,hd,hn⟩⟩

def make (e : Exterior) (hk : 0 < k) : Packet e k := Classical.choice (exists_packet e hk)

def cut (e : Exterior) := horizonScale e * 60
theorem above (e : Exterior) : horizonScale e < cut e :=
  lt_mul_of_one_lt_right (horizonScale_pos e) (by norm_num)

variable (w : Packet e k)
def L := loss w.incoming (cut e)
def d := Complex.normSq (w.incoming.field (cut e) +
  w.outgoing.M (cut e) * w.incoming.velocity (cut e))

theorem mem : w.L ∈ Icc (0:ℝ) 1 :=
  ⟨loss_nonneg w.inc (horizonScale_pos e) (above e),sub_le_self _ (Complex.normSq_nonneg _)⟩

theorem formula : exteriorSpectrum e k = N e k / w.d := by
  rw [w.value,w.density]
  exact w.out.wall_eq (horizonScale_pos e) w.positive (above e) _

theorem denominator : w.d = N e k / exteriorSpectrum e k := by
  have hp := w.out.N_pos (horizonScale_pos e).le w.positive (above e)
  rw [w.formula,w.density,div_div_eq_mul_div]
  exact (mul_div_cancel_left₀ _ hp.ne').symm

theorem cross :
    |w.d-(1-w.L)| ≤
      2*|(w.outgoing.M (cut e)).re| *√w.L + Complex.normSq (w.outgoing.M (cut e)) +
      2*k^2*(horizonScale e)^2*N e k := by
  let z := w.incoming.field (cut e)
  let v := w.incoming.velocity (cut e)
  let m := w.outgoing.M (cut e)
  have he : rowNorm 1 m z v = Complex.normSq z +
      2*m.re*(z.re*v.re+z.im*v.im)+Complex.normSq m*Complex.normSq v := by
    simp only [rowNorm,Complex.normSq_apply,Complex.one_re,Complex.one_im]
    ring
  have hd := normSq_identity 1 m z v
  have ht := horizonScale_pos e
  have ha := above e
  have hf : -2*m.im*wedge z v = 2*k^2*(horizonScale e)^2*N e k := by
    unfold m z v
    rw [w.inc.area ht ha,w.out.M_im ht.le ha,w.density]
    unfold cut
    field_simp
  rw [one_mul,he,show wedge 1 m = m.im by simp [wedge]] at hd
  have hd' : w.d-(1-w.L) = 2*m.re*(z.re*v.re+z.im*v.im)+
      Complex.normSq m*Complex.normSq v+2*k^2*(horizonScale e)^2*N e k := by
    change Complex.normSq (z + m*v) - (1-(1-Complex.normSq z)) = _
    linarith only [hd,hf]
  have hc : Contractive z v := w.inc.contracts ht ha
  have hp : 0 < N e k := w.density.symm ▸ w.out.N_pos ht.le w.positive ha
  rw [hd']
  refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    exact mul_le_mul_of_nonneg_left hc.cross (by positivity)
  · rw [abs_of_nonneg (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))]
    exact mul_le_of_le_one_right (Complex.normSq_nonneg _) hc.rows.2
  exact (abs_of_nonneg (by positivity)).le

def slopeBound (k : ℝ) := √(wallBound (1/2))*(k*60)
def bound (k u t n : ℝ) := 2*slopeBound k*√u+(slopeBound k^2+2*k^2*n)*t

theorem residual (h : Window e (horizonScale e) 60)
    (hh : 2*√(horizonScale e) ≤ k) (hk : k*cut e ≤ 1/2) :
    |w.d-(1-w.L)| ≤ horizonScale e * bound k w.L (horizonScale e) (N e k) := by
  have hp := w.positive
  have ht := h.positive
  let b := (1/2:ℝ)/k
  have hb : cut e ≤ b := (le_div_iff₀ hp).mpr (by linarith)
  have hx := h.limit_radius hh hp
  have hu := w.out.impedance_bound w.ref (thermal_speed e ht) hp h.above hb
    (by norm_num : (0:ℝ) < 1/2) (fun _ hr => h.floor ⟨hr.1,hr.2.trans hx⟩)
    (mul_div_cancel₀ _ hp.ne')
  have hs : Complex.normSq (w.outgoing.M (cut e)) ≤ (slopeBound k*horizonScale e)^2 := by
    have hc : 0 ≤ wallBound (1/2) := by unfold wallBound; positivity
    refine hu.trans_eq ?_
    unfold slopeBound
    simp only [mul_pow,Real.sq_sqrt hc]
    ring
  have hr : |(w.outgoing.M (cut e)).re| ≤ slopeBound k*horizonScale e := by
    apply abs_le_of_sq_le_sq _ (by unfold slopeBound; positivity)
    rw [Complex.normSq_apply] at hs
    linarith only [hs,mul_self_nonneg (w.outgoing.M (cut e)).im]
  refine w.cross.trans ((add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2))
      (Real.sqrt_nonneg w.L)) hs) _).trans_eq ?_)
  unfold bound
  ring

end Packet
end LocalSpectrum

end HawkingRadiation
