import HawkingRadiation.PrecisionSlopeResidual

/-! # Moving the derivative bound to the exact optimizer

With the reciprocal radius in [0,1/2], the divided differences of the
two partial derivatives have small explicit bounds. They control both
the displacement of the stationary point and the change of slope.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Precision
open Layer Support

variable {c : ℝ}

private theorem coefficients {a b : ℝ} (ha : a ∈ Icc (0:ℝ) (1/2))
    (hb : b ∈ Icc (0:ℝ) (1/2)) (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |8-16*c^2*a^3| ≤ 8 ∧
    |-40*c*(a+b)+16*(3-center)*c^2*(a^2+a*b+b^2)| ≤ 10 ∧
    |-4+16*c*a^2| ≤ 4 ∧ |40-16*(3-center)*c*(a+b)| ≤ 40 := by
  have ha₀ := ha.1
  have hb₀ := hb.1
  have hc₀ := hc.1
  have hp : 0 ≤ 3-center := by norm_num [center]
  have hu : a+b ≤ 1 := by linarith only [ha.2,hb.2]
  have hv : a^2+a*b+b^2 ≤ 1 := by
    linarith only [pow_le_pow_left₀ (by positivity) hu 2,mul_nonneg ha₀ hb₀]
  have h₁ : 16*c^2*a^3 ≤ 8 := by
    calc 16*c^2*a^3 ≤ 16*(1/4:ℝ)^2*(1/2:ℝ)^3 := by gcongr <;> first | exact hc.2 | exact ha.2
         _ ≤ 8 := by norm_num
  have h₂ : 40*c*(a+b) ≤ 10 := by
    calc 40*c*(a+b) ≤ 40*(1/4:ℝ)*1 := by gcongr; exact hc.2
         _ ≤ 10 := by norm_num
  have h₃ : 16*(3-center)*c^2*(a^2+a*b+b^2) ≤ 10 := by
    calc 16*(3-center)*c^2*(a^2+a*b+b^2) ≤ 16*(3-center)*(1/4:ℝ)^2*1 := by
           gcongr
           exact hc.2
         _ ≤ 10 := by norm_num [center]
  have h₄ : 16*c*a^2 ≤ 4 := by
    calc 16*c*a^2 ≤ 16*(1/4:ℝ)*(1/2:ℝ)^2 := by gcongr <;> first | exact hc.2 | exact ha.2
         _ ≤ 4 := by norm_num
  have h₅ : 16*(3-center)*c*(a+b) ≤ 40 := by
    calc 16*(3-center)*c*(a+b) ≤ 16*(3-center)*(1/4:ℝ)*1 := by gcongr; exact hc.2
         _ ≤ 40 := by norm_num [center]
  refine ⟨abs_le.mpr ⟨by linarith,sub_le_self _ (by positivity)⟩,
    abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨le_add_of_nonneg_right (by positivity),by linarith⟩,
    abs_le.mpr ⟨by linarith,sub_le_self _ (by positivity)⟩⟩
  · linarith only [h₂,show 0 ≤ 16*(3-center)*c^2*(a^2+a*b+b^2) by positivity]
  · linarith only [h₃,show 0 ≤ 40*c*(a+b) by positivity]

private theorem diff_product {a b u v : ℝ} (ha : |a| ≤ u) (hb : |b| ≤ v) :
    |a*b| ≤ u*v := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

private theorem partial_change {x y : ℝ} (hx : 23/10 ≤ x) (hy : 23/10 ≤ y)
    (hc : c ∈ Icc (0:ℝ) (1/4)) (hd : |x-y| ≤ 43/10^18) :
    |Rx lStar x c - Rx center y c| ≤ 910/10^18 ∧
    |Rc lStar x c - Rc center y c| ≤ 496/10^18 := by
  have hp : 0 < x := by linarith
  have hq : 0 < y := by linarith
  have ha : 1/x ∈ Icc (0:ℝ) (1/2) := ⟨by positivity, (div_le_iff₀ hp).mpr (by linarith)⟩
  have hb : 1/y ∈ Icc (0:ℝ) (1/2) := ⟨by positivity, (div_le_iff₀ hq).mpr (by linarith)⟩
  have hd' : |1/x-1/y| ≤ 11/10^18 := by
    rw [show 1/x-1/y = (y-x)/(x*y) by field_simp,abs_div,abs_of_pos (mul_pos hp hq),
      div_le_iff₀ (mul_pos hp hq),abs_sub_comm]
    linarith only [hd,mul_le_mul hx hy (by norm_num) hp.le]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := coefficients ha hb hc
  have hl := lStar_close Finite.meanA_interval
  constructor
  · rw [show Rx lStar x c-Rx center y c =
        ((-16)*(x-y)+(8-16*c^2*(1/x)^3)*(lStar-center))+
        (-40*c*(1/x+1/y)+16*(3-center)*c^2*((1/x)^2+1/x*(1/y)+(1/y)^2))*(1/x-1/y) by
        unfold Rx Support.slope
        field_simp
        ring]
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (diff_product (by norm_num : |(-16:ℝ)| ≤ 16) hd)
        (diff_product h₁ hl))) (diff_product h₂ hd')).trans ?_)
    norm_num
  · rw [show Rc lStar x c-Rc center y c =
        (-4+16*c*(1/x)^2)*(lStar-center)+(40-16*(3-center)*c*(1/x+1/y))*(1/x-1/y) by
        unfold Rc
        field_simp
        ring]
    exact (abs_add_le _ _).trans ((add_le_add (diff_product h₃ hl)
      (diff_product h₄ hd')).trans (by norm_num))

theorem xc_close' (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |Layer.Xc lStar c - 8*root.diff.atC c| ≤ 1/(3*10^15) := by
  let u := 8*root.diff.atC c
  let x := X lStar c
  let y := root.atC c
  have hx : 23/10 ≤ x := (X_mem lStar_mem hc).1.le
  have hd : |x-y| ≤ 43/10^18 :=
    (root_error lStar_mem hc).trans (error_at_star Finite.meanA_interval)
  obtain ⟨hr,hq⟩ := partial_change hx (root_mem hc).1 hc hd
  have h : |Rx lStar x c*u+Rc lStar x c| ≤ 2545/10^18 := by
    rw [show Rx lStar x c*u+Rc lStar x c =
      (Rx center y c*u+Rc center y c)+((Rx lStar x c-Rx center y c)*u+
        (Rc lStar x c-Rc center y c)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add (xc_residual hc)
      ((abs_add_le _ _).trans (add_le_add (diff_product hr (root_diff_bound' hc)) hq))).trans
      (by norm_num))
  have hs : 77/10 ≤ |Rx lStar x c| := by
    rw [Rx,abs_neg]
    exact (slope_lower lStar_mem hc hx hx).le.trans (le_abs_self _)
  have ht : 0 < |Rx lStar x c| := by linarith
  change |-Rc lStar x c / Rx lStar x c-u| ≤ _
  rw [div_sub' (Rx_neg lStar_mem hc).ne,abs_div,div_le_iff₀ ht,
    show -Rc lStar x c-Rx lStar x c*u = -(Rx lStar x c*u+Rc lStar x c) by ring,abs_neg]
  linarith only [h,hs]

theorem xc_close (hc : c ∈ Icc (0:ℝ) (1/4)) :
    |Layer.Xc lStar c - 8*root.diff.atC c| ≤ 1.5 / 10^15 :=
  (xc_close' hc).trans (by norm_num)

end HawkingRadiation.Precision
