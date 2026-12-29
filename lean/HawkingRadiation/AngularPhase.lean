import HawkingRadiation.AngularCanonical

/-! # Phase independence of the angular transmission

The limiting horizon norm and the current force the horizon matrix to
be a rotation. Consequently all choices have the same incident energy. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

variable {e : Exterior} {Λ w r B C : ℝ}

namespace Scattering

variable (z : Scattering e Λ w B)

theorem inner_form :
    Tendsto z.re.left (𝓝[>] 1) (𝓝 (w^2)) ∧
    Tendsto z.im.left (𝓝[>] 1) (𝓝 (w^2)) ∧
    Tendsto (z.re.dotL z.im) (𝓝[>] 1) (𝓝 0) := by
  let a := fun r => z.re.left r
  let b := fun r => z.im.left r
  let d := z.re.dotL z.im
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have hd : Tendsto (fun r => (a r-b r)^2+4*(d r)^2) (𝓝[>] 1) (𝓝 0) := by
    have hu := (tendsto_const_nhds (x := 4*w^4)).div (hr.pow 4) (by norm_num)
    have hh := (z.horizon.pow 2).sub hu
    rw [one_pow,div_one,show (2*w^2)^2-4*w^4 = 0 by ring] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr'
    have he := z.re.gram_det z.im r
    rw [z.flux r hr'] at he
    unfold a b d
    simp only [Pi.div_apply]
    linear_combination 4*he
  have h₁ : Tendsto (fun r => |a r-b r|) (𝓝[>] 1) (𝓝 0) := by
    have hh := hd.sqrt
    rw [sqrt_zero] at hh
    exact squeeze_zero (fun _ => abs_nonneg _) (fun r =>
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (d r)])) hh
  have h₂ : Tendsto (fun r => |d r|) (𝓝[>] 1) (𝓝 0) := by
    have hh := hd.sqrt
    rw [sqrt_zero] at hh
    exact squeeze_zero (fun _ => abs_nonneg _) (fun r =>
      Real.le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg (a r-b r),sq_nonneg (d r)])) hh
  have hh : Tendsto (fun r => a r-b r) (𝓝[>] 1) (𝓝 0) :=
    by rw [tendsto_zero_iff_abs_tendsto_zero]; exact h₁
  refine ⟨?_,?_,by rw [tendsto_zero_iff_abs_tendsto_zero]; exact h₂⟩
  · have hu := (z.horizon.add hh).div_const 2
    rw [add_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
    exact hu.congr fun r => by unfold a b; ring
  · have hu := (z.horizon.sub hh).div_const 2
    rw [sub_zero,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hu
    exact hu.congr fun r => by unfold a b; ring

theorem decompose (z : Scattering e Λ w B) (X : Mode e Λ w) (hw : 0 < w) :
    ∃ a b, ∀ r, 1 < r →
      X.u r = a*z.re.u r+b*z.im.u r ∧ X.q r = a*z.re.q r+b*z.im.q r := by
  refine ⟨X.flux z.im 2/w,z.re.flux X 2/w,?_⟩
  intro r hr
  rw [← X.flux_eq z.im (by norm_num : (1:ℝ) < 2) hr,
    ← z.re.flux_eq X (by norm_num : (1:ℝ) < 2) hr]
  have he := z.flux r hr
  unfold Mode.flux at he ⊢
  constructor <;> field_simp
  · linear_combination -X.u r*he
  · linear_combination -X.q r*he

theorem coeff_norm {X : Mode e Λ w} {a b : ℝ}
    (h : ∀ r, 1 < r → X.u r = a*z.re.u r+b*z.im.u r ∧ X.q r = a*z.re.q r+b*z.im.q r)
    (ht : Tendsto X.left (𝓝[>] 1) (𝓝 (w^2))) (hw : 0 < w) : a^2+b^2 = 1 := by
  obtain ⟨hu,hv,hd⟩ := z.inner_form
  have he := ((hu.const_mul (a^2)).add (hd.const_mul (2*a*b))).add (hv.const_mul (b^2))
  have hh : Tendsto X.left (𝓝[>] 1) (𝓝 (a^2*w^2+2*a*b*0+b^2*w^2)) := by
    refine he.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    rw [← Mode.mix_left]
    simp only [Mode.left,Mode.v,Mode.mix,(h r hr).1,(h r hr).2]
  apply mul_right_cancel₀ (pow_pos hw 2).ne'
  linarith [tendsto_nhds_unique hh ht]

theorem unique (z : Scattering e Λ w B) (q : Scattering e Λ w C) (hw : 0 < w) : B = C := by
  obtain ⟨a,b,ha⟩ := z.decompose q.re hw
  obtain ⟨c,d,hc⟩ := z.decompose q.im hw
  have he := z.coeff_norm ha q.inner_form.1 hw
  have hf := z.coeff_norm hc q.inner_form.2.1 hw
  have hi : a*d-b*c = 1 := by
    have hu := z.flux 2 (by norm_num)
    have hv := q.flux 2 (by norm_num)
    unfold Mode.flux at hu hv
    have ht : (1:ℝ) < 2 := by norm_num
    rw [(ha 2 ht).1,(ha 2 ht).2,(hc 2 ht).1,(hc 2 ht).2] at hv
    apply mul_right_cancel₀ hw.ne'
    linear_combination hv - (a*d-b*c)*hu
  have h₁ : a = d := by nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
  have h₂ : c = -b := by nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
  subst d
  subst c
  refine tendsto_nhds_unique z.infinity (q.infinity.congr' ?_)
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hy : q.re.y r = a*z.re.y r+b*z.im.y r := by
    rw [Mode.y,(ha r hr).1]; unfold Mode.y; ring
  have hy' : q.im.y r = -b*z.re.y r+a*z.im.y r := by
    rw [Mode.y,(hc r hr).1]; unfold Mode.y; ring
  have hp : q.re.p r = a*z.re.p r+b*z.im.p r := by
    rw [Mode.p,(ha r hr).1,(ha r hr).2]; unfold Mode.p; ring
  have hp' : q.im.p r = -b*z.re.p r+a*z.im.p r := by
    rw [Mode.p,(hc r hr).1,(hc r hr).2]; unfold Mode.p; ring
  unfold Mode.right
  rw [hy,hy',hp,hp']
  linear_combination (z.re.p r^2+z.im.p r^2+w^2*(z.re.y r^2+z.im.y r^2))*he

end Scattering

theorem Physical.unique {s : Spectrum} (hs : Physical e s) (l : ℕ) (hl : 1 ≤ l)
    (hw : 0 < w) : s.Γ l w = (spectrum e).Γ l w := by
  obtain ⟨_,⟨z⟩,hz⟩ := hs l hl w hw
  obtain ⟨q⟩ := scattering e (eigen l) hw
  rw [hz,z.unique q hw]
  rfl

end HawkingRadiation.Angular
