import HawkingRadiation.ReferenceWaveOrbit

/-! # Local estimates for second-order Schwarzschild scattering

The singular-looking velocity is estimated by integrating the flux
from the actual cut. Polynomial losses in k are harmless against the
Planck weight. All estimates here hold for every positive k.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

variable {a b k m r x : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}

theorem compare {F G : ℝ → ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, ∃ d e, HasDerivAt F d x ∧ HasDerivAt G e x ∧ |d| ≤ e) :
    |F b-F a| ≤ G b-G a := by
  have hh : MonotoneOn (fun x => G x - F x) (Icc a b) := by
    refine mono_of_deriv (convex_Icc a b) ?_
    intro x hx
    obtain ⟨_,_,hd',he',hh⟩ := hd x hx
    exact ⟨_,he'.fun_sub hd',sub_nonneg.mpr (abs_le.mp hh).2⟩
  have hu : MonotoneOn (fun x => G x + F x) (Icc a b) := by
    refine mono_of_deriv (convex_Icc a b) ?_
    intro x hx
    obtain ⟨_,_,hd',he',hh⟩ := hd x hx
    exact ⟨_,he'.fun_add hd',by linarith [(abs_le.mp hh).1]⟩
  rw [abs_le]
  constructor <;> linarith only [hu (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab,
    hh (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab]

theorem cos_linear (hx : 0 ≤ x) : |cos x - 1| ≤ x := by
  simpa only [cos_zero,sub_zero,abs_of_nonneg hx] using abs_cos_sub_cos_le x 0

theorem sin_linear (hx : 0 ≤ x) : |sin x - x| ≤ x^2 := by
  have hh := varying (F := fun u => sin u - u) (C := x) hx fun u hu =>
    ⟨_,(hasDerivAt_sin u).fun_sub (hasDerivAt_id' u), (cos_linear hu.1).trans hu.2⟩
  simpa only [sin_zero,sub_zero,sq] using hh

theorem sin_cubic (hx : 0 ≤ x) : |sin x - x| ≤ x^3 := by
  have hh := varying (F := fun u => sin u - u) (C := x^2) hx fun u hu => by
    refine ⟨_,(hasDerivAt_sin u).fun_sub (hasDerivAt_id' u),?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (cos_le_one _))]
    linarith [Throat.cos_bound u,pow_le_pow_left₀ hu.1 hu.2 2,sq_nonneg x]
  rw [sin_zero,sub_zero,sub_zero,sub_zero] at hh
  exact hh.trans_eq (by ring)

theorem sinc_local (hx : 0 < x) : |sinc x-1| ≤ x^2 ∧
    |1-sinc x^2-x^2/3| ≤ 3*x^3 := by
  have hs : |sinc x-1| ≤ x^2 := by
    rw [sinc_of_ne_zero hx.ne',show sin x/x -1 = (sin x-x)/x by field_simp,abs_div,abs_of_pos hx,
      div_le_iff₀ hx]
    exact (sin_cubic hx.le).trans_eq (by ring)
  refine ⟨hs,?_⟩
  have he (u : ℝ) (hu : 0 ≤ u) : |cos u - 1 + u^2/2| ≤ u^3 := by
    have hh := varying (F := fun z => cos z-1+z^2/2) (C := u^2) hu fun z hz => by
      refine ⟨_, ((hasDerivAt_cos z).sub_const 1).fun_add
        (((hasDerivAt_id' z).fun_pow 2).div_const 2),?_⟩
      norm_num
      rw [show -sin z+z = -(sin z-z) by ring,abs_neg]
      exact (sin_linear hz.1).trans (pow_le_pow_left₀ hz.1 hz.2 2)
    norm_num at hh
    exact hh.trans_eq (by ring)
  have ht : |sin x-x+x^3/6| ≤ x^4 := by
    have hh := varying (F := fun z => sin z-z+z^3/6) (C := x^3) hx.le fun z hz => by
      refine ⟨_, ((hasDerivAt_sin z).fun_sub (hasDerivAt_id' z)).fun_add
        (((hasDerivAt_id' z).fun_pow 3).div_const 6),?_⟩
      norm_num
      rw [show 3*z^2/6 = z^2/2 by ring]
      exact (he z hz.1).trans (pow_le_pow_left₀ hz.1 hz.2 3)
    norm_num at hh
    exact hh.trans_eq (by ring)
  have hv : |sinc x - 1 + x^2/6| ≤ x^3 := by
    rw [sinc_of_ne_zero hx.ne',show sin x/x -1+x^2/6 = (sin x-x+x^3/6)/x by field_simp,
      abs_div,abs_of_pos hx,div_le_iff₀ hx]
    exact ht.trans_eq (by ring)
  have h₀ : |sinc x-1| ≤ x := by
    rw [sinc_of_ne_zero hx.ne',show sin x/x -1 = (sin x-x)/x by field_simp,
      abs_div,abs_of_pos hx,div_le_iff₀ hx]
    exact (sin_linear hx.le).trans_eq (by ring)
  have hu := mul_le_mul h₀ hs (abs_nonneg _) hx.le
  rw [← sq,sq_abs] at hu
  rw [abs_le]
  constructor <;> linarith only [hu,(abs_le.mp hv).1,(abs_le.mp hv).2,sq_nonneg (sinc x-1),
    pow_nonneg hx.le 3]

structure Cut (w : Wave (schwarzschild m) k (Ioi m)) (a : ℝ) : Prop where
  positive : 0 < k
  mass : 0 ≤ m
  inside : m < a
  gap : 6*m ≤ a
  wall : Reflecting w a

namespace Cut

variable (h : Cut w a)
include h

theorem pos : 0 < a := h.mass.trans_lt h.inside

theorem floor (hx : a ≤ x) : 1/2 ≤ schwarzschild m x := by
  have hp := h.pos.trans_le hx
  have hm : m/x ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith [h.gap,h.mass])
  exact le_sub_comm.mp (by linarith)

theorem diff (hx : a ≤ x) : x/2 ≤ x-m := by linarith [h.gap,h.mass]

theorem field (hx : a ≤ x) : |w.u x-1| ≤ k^2*x^2 := by
  have hu := h.wall.field_lower (Schwarzschild.speed h.mass) h.positive h.inside
    (by norm_num : (0:ℝ) < 1/2) (fun _ hz => h.floor hz.1) (right_mem_Icc.mpr hx)
  have hv := (h.wall.component_bounds (Schwarzschild.speed h.mass) h.inside hx).1
  norm_num at hu
  rw [abs_le]
  constructor <;> linarith only [hu,(abs_le.mp hv).2,sq_nonneg (k*x)]

theorem velocity (hx : a ≤ x) :
    |w.v x + k*x/3| ≤ 3*k*a+2*k^3*x^3 := by
  have hk := h.positive
  have ha := h.pos
  have hp := ha.trans_le hx
  let F (z : ℝ) := z^2*w.v z + k*z^3/3
  have hh := varying (F := F) (C := 2*k*x*(a+k^2*x^3)) hx fun z hz => by
    have hz' := h.inside.trans_le hz.1
    have h₀ := ha.trans_le hz.1
    have h₁ := sub_pos.mpr hz'
    have h₂ := (Schwarzschild.speed h.mass).pos hz'
    refine ⟨-k*z*(z*(w.u z-1)+m)/schwarzschild m z,?_,?_⟩
    · apply ((w.dflux hz').fun_add
        ((((hasDerivAt_id' z).fun_pow 3).const_mul k).div_const 3)).congr_deriv
      norm_num
      unfold schwarzschild
      field_simp
      ring
    · have he : |z*(w.u z-1)+m| ≤ a + k^2*x^3 := by
        refine (abs_add_le ..).trans ?_
        rw [abs_of_nonneg h.mass,abs_mul,abs_of_pos h₀]
        have hv := mul_le_mul_of_nonneg_left (h.field hz.1) h₀.le
        linarith only [hv,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀.le hz.2 3)
          (sq_nonneg k), h.inside.le]
      rw [abs_div,abs_of_pos h₂,abs_mul,abs_mul,abs_neg,abs_of_pos hk,abs_of_pos h₀,
        div_le_iff₀ h₂]
      have hv := mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hk.le) he (abs_nonneg _)
        (by positivity)
      linarith only [hv,mul_le_mul_of_nonneg_left (h.floor hz.1)
        (show 0 ≤ 2*k*x*(a+k^2*x^3) by positivity)]
  have he : F a = k*a^3/3 := by simp [F,h.wall.2]
  rw [he] at hh
  have hu := (abs_sub_abs_le_abs_sub (F x) (k*a^3/3)).trans hh
  unfold F at hu
  rw [abs_of_pos (by positivity : 0 < k*a^3/3),
    show x^2*w.v x+k*x^3/3 = x^2*(w.v x+k*x/3) by ring,
    abs_mul,abs_of_pos (by positivity : 0 < x^2)] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hp)
  linarith only [hu,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hx 2)
    (show 0 ≤ k*a by positivity),show 0 ≤ k*a^2*x by positivity,
    show 0 ≤ k^3*x^4*a by positivity,show 0 ≤ k*a*x^2 by positivity]

theorem ratios (hx : a ≤ x) :
    |w.v x/(x-m)+k/3| ≤ 8*k*a/x+4*k^3*x^2 ∧
    |x*w.u x/(x-m)-1| ≤ 2*a/x+2*k^2*x^2 := by
  have hk := h.positive
  have ha := h.pos
  have hp := ha.trans_le hx
  have hm := h.mass
  have hd := sub_pos.mpr (h.inside.trans_le hx)
  constructor
  · rw [show w.v x/(x-m)+k/3 = (w.v x+k*x/3-k*m/3)/(x-m) by field_simp; ring,
      abs_div,abs_of_pos hd,div_le_iff₀ hd]
    refine (abs_sub ..).trans ?_
    rw [abs_of_nonneg (by positivity : 0 ≤ k*m/3)]
    have he := mul_le_mul_of_nonneg_left (h.diff hx) (show 0 ≤ 8*k*a/x+4*k^3*x^2 by positivity)
    rw [show (8*k*a/x+4*k^3*x^2)*(x/2) = 4*k*a+2*k^3*x^3 by field_simp; ring] at he
    linarith only [he,h.velocity hx,mul_nonneg hk.le hm,mul_le_mul_of_nonneg_left h.inside.le hk.le]
  · rw [show x*w.u x/(x-m)-1 = (x*(w.u x-1)+m)/(x-m) by field_simp; ring,
      abs_div,abs_of_pos hd,div_le_iff₀ hd]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_of_pos hp,abs_of_nonneg hm]
    have he := mul_le_mul_of_nonneg_left (h.diff hx) (show 0 ≤ 2*a/x+2*k^2*x^2 by positivity)
    rw [show (2*a/x+2*k^2*x^2)*(x/2) = a+k^2*x^3 by field_simp] at he
    linarith only [he,mul_le_mul_of_nonneg_left (h.field hx) hp.le,h.inside.le]

end Cut
end HawkingRadiation.ReferenceWave.Outer
