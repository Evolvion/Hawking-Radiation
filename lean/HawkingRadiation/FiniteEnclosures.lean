import HawkingRadiation.Coefficients
import Mathlib.Analysis.Real.Pi.Bounds

/-!
Directed endpoint inequalities for the coefficient table. The thermal,
geometric and harmonic input intervals are proved separately and combined
in HawkingRadiation.CoefficientTable.
-/

noncomputable section
namespace HawkingRadiation.Finite

open Set Real

private abbrev Bounds (x l u : ℝ) := x ∈ Icc l u

namespace Bounds

variable {x y a b c d : ℝ}

private theorem point (x : ℝ) : Bounds x x x := ⟨le_rfl, le_rfl⟩

private theorem widen (hx : Bounds x a b) (h₁ : c ≤ a) (h₂ : b ≤ d) :
    Bounds x c d := ⟨h₁.trans hx.1, hx.2.trans h₂⟩

private theorem plus (hx : Bounds x a b) (hy : Bounds y c d) :
    Bounds (x+y) (a+c) (b+d) :=
  ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩

private theorem minus (hx : Bounds x a b) (hy : Bounds y c d) :
    Bounds (x-y) (a-d) (b-c) :=
  ⟨sub_le_sub hx.1 hy.2, sub_le_sub hx.2 hy.1⟩

private theorem times (hx : Bounds x a b) (hy : Bounds y c d) (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Bounds (x*y) (a*c) (b*d) :=
  ⟨mul_le_mul hx.1 hy.1 hc (ha.trans hx.1),
    mul_le_mul hx.2 hy.2 (hc.trans hy.1) (ha.trans (hx.1.trans hx.2))⟩

private theorem timesNeg (hx : Bounds x a b) (hy : Bounds y c d) (ha : 0 ≤ a) (hd : d ≤ 0) :
    Bounds (x*y) (b*c) (a*d) :=
  ⟨(mul_le_mul_of_nonneg_left hy.1 (ha.trans (hx.1.trans hx.2))).trans
      (mul_le_mul_of_nonpos_right hx.2 (hy.2.trans hd)),
    (mul_le_mul_of_nonneg_left hy.2 (ha.trans hx.1)).trans
      (mul_le_mul_of_nonpos_right hx.1 hd)⟩

private theorem quotient (hx : Bounds x a b) (hy : Bounds y c d) (ha : 0 ≤ a) (hc : 0 < c) :
    Bounds (x/y) (a/d) (b/c) :=
  ⟨div_le_div₀ (ha.trans hx.1) hx.1 (hc.trans_le hy.1) hy.2,
   div_le_div₀ (ha.trans (hx.1.trans hx.2)) hx.2 hc hy.1⟩

private theorem scale (hx : Bounds x a b) (c : ℝ) (hc : 0 ≤ c) :
    Bounds (c*x) (c*a) (c*b) :=
  ⟨mul_le_mul_of_nonneg_left hx.1 hc, mul_le_mul_of_nonneg_left hx.2 hc⟩

private theorem over (hx : Bounds x a b) (c : ℝ) (hc : 0 ≤ c) :
    Bounds (x/c) (a/c) (b/c) :=
  ⟨div_le_div_of_nonneg_right hx.1 hc, div_le_div_of_nonneg_right hx.2 hc⟩

private theorem square (hx : Bounds x a b) (ha : 0 ≤ a) :
    Bounds (x^2) (a^2) (b^2) :=
  ⟨pow_le_pow_left₀ ha hx.1 _, pow_le_pow_left₀ (ha.trans hx.1) hx.2 _⟩

end Bounds

private theorem piBounds : Bounds π 3.14159265358979323846 3.14159265358979323847 :=
  ⟨pi_gt_d20.le, pi_lt_d20.le⟩

private theorem hBounds : Bounds h (10/21) (10/21) := Bounds.point _

theorem gamma_RN_enclosure {d₀ : ℝ}
    (hd : d₀ ∈ Icc 0.20610628471022704 0.20610628471022764) (m : ℝ) :
    gamma 2 1 0 1 9 m d₀ ∈ Icc 4.06580603759746 4.06580603759747 := by
  have hp := ((piBounds.square (by norm_num)).scale 4 (by norm_num)).over 3 (by norm_num)
  have he := ((Bounds.point 22).minus hp).times hBounds (by norm_num) (by norm_num)
  have hγ := ((Bounds.point 17).plus he).minus (Bounds.scale hd 24 (by norm_num))
  rw [← gamma_RN m d₀] at hγ
  have hx := hγ.over 4 (by norm_num)
  rw [mul_div_cancel_left₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hx
  exact hx.widen (by norm_num) (by norm_num)


section Optimum

variable {μ A b M m d₀ : ℝ} (hμ : μ ∈ Icc 1.9165496219634224 1.9165496219634235)
    (hA : A ∈ Icc 0.9820356580089375 0.9820356580089378)
    (hb : b ∈ Icc (-0.0024056936107100) (-0.0024056936106984))
    (hM : M ∈ Icc 10.63430904115159 10.63430904115559)
    (hm : m ∈ Icc 0.60991826737148412 0.60991826737148413)
    (hd : d₀ ∈ Icc 0.20610628471022704 0.20610628471022764)

include hμ in
private theorem cpBounds : Bounds (cPlus μ) 3.8330992439268448 3.8330992439268470 :=
  (Bounds.scale hμ 2 (by norm_num)).widen (by norm_num) (by norm_num)

include hA in
private theorem cmBounds : Bounds (cMinus A) 4.07317185214021505 4.07317185214021631 :=
  ((Bounds.point 4).quotient hA (by norm_num) (by norm_num)).widen
    (by norm_num) (by norm_num)

include hμ in
private theorem bpBounds : Bounds (bPlus μ 0) 6.73413116465491840 6.73413116465492614 := by
  have ht := ((Bounds.square hμ (by norm_num)).scale 11 (by norm_num)).over 6 (by norm_num)
  unfold bPlus
  rw [mul_zero, zero_div, sub_zero]
  exact ht.widen (by norm_num) (by norm_num)

include hA hb in
private theorem bmBounds : Bounds (bMinus A b) 6.21172454790023870 6.21172454790028976 := by
  have ht := (Bounds.point 6).quotient (Bounds.square hA (by norm_num)) (by norm_num) (by norm_num)
  have hs := (cmBounds hA).timesNeg hb (by norm_num) (by norm_num)
  exact (ht.plus hs).widen (by norm_num) (by norm_num)

include hμ hA hb in
theorem kappa_enclosure : kappa μ A b 0 ∈ Icc 3.08234659822741 3.08234659822744 :=
  (((bpBounds hμ).plus (bmBounds hA hb)).scale (5/21) (by norm_num)).widen
    (by norm_num) (by norm_num)

include hμ hA hm in
theorem sigma_enclosure : sigma μ A m ∈ Icc 2.93987722280417 2.93987722280418 := by
  have hm' := piBounds.times hm (by norm_num) (by norm_num)
  have h₁ := (hm'.times hμ (by norm_num) (by norm_num)).over 2 (by norm_num)
  have h₂ := ((Bounds.point 3).minus hm').quotient hA (by norm_num) (by norm_num)
  exact (h₁.plus h₂).widen (by norm_num) (by norm_num)


include hμ hA hM in
private theorem bracketBounds :
    Bounds (2*(M-cPlus μ-cMinus A)-4 + π^2/12*
      (cPlus μ^2+cMinus A^2-3*cPlus μ*cMinus A))
      (-11.337593813129934) (-11.337593813121869) := by
  have hp := cpBounds hμ
  have hq := cmBounds hA
  have hx := ((hp.square (by norm_num)).plus (hq.square (by norm_num))).minus
    ((hp.scale 3 (by norm_num)).times hq (by norm_num) (by norm_num))
  have hy := ((piBounds.square (by norm_num)).over 12 (by norm_num)).timesNeg
    hx (by norm_num) (by norm_num)
  have hz := (((Bounds.minus hM hp).minus hq).scale 2 (by norm_num)).minus (Bounds.point 4)
  exact (hz.plus hy).widen (by norm_num) (by norm_num)

include hμ hA hm in
private theorem crossBounds :
    Bounds (7*π*m/8*cMinus A*(cPlus μ-cMinus A))
      (-1.639475425442396) (-1.639475425442371) := by
  have h₁ := ((piBounds.scale 7 (by norm_num)).times hm
    (by norm_num) (by norm_num)).over 8 (by norm_num)
  have h₂ := h₁.times (cmBounds hA) (by norm_num) (by norm_num)
  have h₃ := (cpBounds hμ).minus (cmBounds hA)
  exact (h₂.timesNeg h₃ (by norm_num) (by norm_num)).widen (by norm_num) (by norm_num)

include hμ hA hb hM hm hd in
theorem gamma_enclosure : gamma μ A b 0 M m d₀ ∈ Icc 4.39597373841765 4.39597373841864 := by
  have hterm := (Bounds.point h).timesNeg (bracketBounds hμ hA hM) (by norm_num [h]) (by norm_num)
  rw [mul_comm h] at hterm
  have h₂ := (((bpBounds hμ).plus (bmBounds hA hb)).scale 2 (by norm_num)).times
    (hBounds.minus hd) (by norm_num) (by norm_num)
  have h₃ := (bmBounds hA hb).over 6 (by norm_num)
  have h₄ := (((cmBounds hA).square (by norm_num)).scale 9 (by norm_num)).over 8 (by norm_num)
  have h₅ := crossBounds hμ hA hm
  have hs := ((((hterm.plus h₂).minus h₃).plus h₄).plus h₅).over 4 (by norm_num)
  exact hs.widen (by norm_num [h]) (by norm_num [h])

end Optimum

end HawkingRadiation.Finite
