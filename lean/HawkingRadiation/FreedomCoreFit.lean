import HawkingRadiation.FreedomCoreBounds

/-!
# Matching a prescribed virtual charged core

For fixed virtual gap δ the two primitives at b = 1+δ³ depend affinely
on ε. A scalar intermediate value argument matches both coefficients of
r²f exactly. This does not require the temperature parametrization of
the smooth reference to be injective.
-/

open Filter Set Real
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Freedom.Inner
variable {δ γ ε r : ℝ}

def span (δ γ ε : ℝ) := Z δ γ ε (join δ) + F δ γ ε (join δ)
def gap (δ γ ε : ℝ) :=
  (span δ γ ε - δ)*(δ + (1-δ)*span δ γ ε) - (2-δ)^2 * F δ γ ε (join δ)
def radius (δ γ ε : ℝ) := join δ * (2-span δ γ ε) / (2-δ)

namespace LayerData

variable (h : LayerData δ γ ε)
include h

theorem span_bounds : ε < span δ γ ε ∧ span δ γ ε ≤ ε + 3*δ^3 := by
  have hb := (join_bounds h.range).1
  have hz := h.Z_upper hb.le
  rw [show join δ - 1 = δ^3 by unfold join; ring] at hz
  have hf := h.F_upper (right_mem_Icc.mpr hb.le)
  unfold span
  exact ⟨lt_add_of_le_of_pos (h.Z_bounds hb.le).1 (h.F_pos hb), by
    linarith only [hf,hz,mul_le_mul_of_nonneg_right (show 3*δ ≤ 1 by linarith [h.range.2])
      (pow_nonneg h.range.1.le 3)]⟩

theorem span_pos : 0 < span δ γ ε := h.pos.trans h.span_bounds.1

theorem span_le : span δ γ ε ≤ δ+35*δ^3 := by linarith [h.span_bounds.2,h.temp.2]

theorem gap_neg (he : ε = δ-8*δ^3) : gap δ γ ε < 0 := by
  have hd := h.range.1
  have hu : span δ γ ε < δ := by linarith [h.span_bounds.2,pow_pos hd 3]
  have hv : 0 < 1-δ := by linarith [h.range.2]
  have hf := h.F_pos (join_bounds h.range).1
  have ht := h.span_pos
  exact sub_neg.mpr ((mul_neg_of_neg_of_pos (sub_neg.mpr hu)
    (show 0 < δ+(1-δ)*span δ γ ε by positivity)).trans_le (by positivity))

theorem gap_pos (he : ε = δ+32*δ^3) : 0 < gap δ γ ε := by
  have hb := (join_bounds h.range).1
  have hd := h.range.1
  have hs : 32*δ^3 ≤ span δ γ ε-δ := by linarith [h.span_bounds.1]
  have hv : 0 < 1-δ := by linarith [h.range.2]
  have hu : (2-δ)^2 ≤ 4 := by nlinarith
  have ht := mul_le_mul hs
    (le_add_of_nonneg_right (mul_nonneg hv.le h.span_pos.le) (a := δ)) hd.le
    (by linarith [pow_pos hd 3])
  unfold gap
  linarith only [ht,mul_le_mul hu (h.F_upper (right_mem_Icc.mpr hb.le))
    (h.F_pos hb).le (by norm_num),pow_pos hd 4]

theorem span_gt (hg : gap δ γ ε = 0) : δ < span δ γ ε := by
  have hd := h.range.1
  have hv : 0 < 1-δ := by linarith [h.range.2]
  have hu : 0 < 2-δ := by linarith
  have ht := h.span_pos
  have hf := h.F_pos (join_bounds h.range).1
  have hz : 0 < (span δ γ ε-δ)*(δ+(1-δ)*span δ γ ε) := by
    rw [sub_eq_zero.mp hg]
    positivity
  exact sub_pos.mp (pos_of_mul_pos_left hz (by positivity))

end LayerData

theorem find_temperature (hd : δ ∈ Ioc (0:ℝ) (1/100))
    (hγ : γ ∈ Icc (δ+32*δ^3) 1) :
    ∃ ε, LayerData δ γ ε ∧ gap δ γ ε = 0 := by
  have hh : δ-8*δ^3 ≤ δ+32*δ^3 := by linarith [pow_pos hd.1 3]
  have ha : LayerData δ γ (δ-8*δ^3) := ⟨hd,hγ,left_mem_Icc.mpr hh⟩
  have hb : LayerData δ γ (δ+32*δ^3) := ⟨hd,hγ,right_mem_Icc.mpr hh⟩
  have hc : Continuous (gap δ γ) := by unfold gap span Z F; fun_prop
  obtain ⟨ε,hε,he⟩ := intermediate_value_Icc hh hc.continuousOn
    (show 0 ∈ Icc _ _ from ⟨(ha.gap_neg rfl).le,(hb.gap_pos rfl).le⟩)
  exact ⟨ε,⟨hd,hγ,hε⟩,he⟩

structure Fit (δ γ ε R : ℝ) : Prop extends LayerData δ γ ε where
  match_gap : gap δ γ ε = 0
  exact_radius : R = radius δ γ ε

namespace Fit
variable {R : ℝ} (h : Fit δ γ ε R)
include h

theorem mass : join δ*(2-span δ γ ε) = R*(2-δ) := by
  have hd : 0 < 2-δ := by linarith [h.range.2]
  rw [h.exact_radius,radius,div_mul_cancel₀ _ hd.ne']

theorem charge : (join δ)^2*(1-Z δ γ ε (join δ)) = R^2*(1-δ) := by
  have hg := h.match_gap
  have hm := congrArg (fun x : ℝ => x^2) h.mass
  apply mul_left_cancel₀ (show (2-δ)^2 ≠ 0 from (sq_pos_of_pos (by linarith [h.range.2])).ne')
  unfold gap span at hg
  unfold span at hm
  linear_combination -(join δ)^2 * hg + (1-δ)*hm

theorem before : R < join δ := by
  have hj : 0 < join δ := zero_lt_one.trans (join_bounds h.range).1
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ 2-δ by linarith [h.range.2])
  rw [← h.mass]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (h.span_gt h.match_gap) 2) hj

theorem lower : 1-70*δ^3 ≤ R := by
  have hj := join_bounds h.range
  have h₀ : R ≤ join δ := h.before.le
  have h₁ := mul_le_mul_of_nonneg_left h.span_le (zero_le_one.trans hj.1.le)
  have h₂ := mul_le_mul_of_nonneg_right hj.2 (pow_nonneg h.range.1.le 3)
  have h₃ := mul_le_mul_of_nonneg_right (show δ ≤ 1 by linarith [h.range.2]) (sub_nonneg.mpr h₀)
  have h₄ : join δ = 1+δ^3 := rfl
  linarith only [h.mass,h₁,h₂,h₃,h₀,h₄,pow_pos h.range.1 3]

theorem bounds : R ∈ Icc (9/10:ℝ) (11/10) :=
  ⟨by linarith [h.lower,cube_small h.range,h.range.2],h.before.le.trans (join_bounds h.range).2⟩

theorem pos_radius : 0 < R := by linarith [h.bounds.1]

theorem error : |R-1|+|join δ-1| ≤ 71*δ^3 := by
  have hh : join δ-1 = δ^3 := by unfold join; ring
  have hu : R ≤ 1+δ^3 := h.before.le
  rw [hh,abs_of_pos (pow_pos h.range.1 3)]
  exact add_le_add (show |R-1| ≤ 70*δ^3 from abs_le.mpr
    ⟨by linarith [h.lower],by linarith [pow_pos h.range.1 3]⟩) le_rfl |>.trans_eq (by ring)
end Fit

end HawkingRadiation.Freedom
