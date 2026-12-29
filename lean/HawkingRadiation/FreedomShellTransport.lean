import HawkingRadiation.FreedomShellGeometry

/-! # Exact angular transport across a change of time normalization -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

open Angular HawkingRadiation.Uniform

namespace Inside

variable {e E : Exterior} {α R Λ w B C r : ℝ} (h : Inside e E R α)
include h

lemma scale : horizonScale E = α*horizonScale e := by
  rw [horizonScale,horizonScale,h.temp,mul_div_assoc]

/-- Pull a column of the new problem back to physical units in the old one. -/
def pull (h : Inside e E R α) (X : Mode E Λ (α*w)) : Local e Λ w (Ioc 1 R) where
  u := X.u
  q r := X.q r/α
  du r hr := by
    refine (X.du r hr.1).congr_deriv ?_
    rw [(h.metric r ⟨hr.1.le,hr.2⟩).2]
    ring
  dq r hr := by
    refine ((X.dq r hr.1).div_const α).congr_deriv ?_
    obtain ⟨ha,hg⟩ := h.metric r ⟨hr.1.le,hr.2⟩
    rw [ha,hg]
    have := h.positive
    have := (e.speed_bounds hr.1).1
    field_simp

omit h in
def restrict (X : Mode e Λ w) (R : ℝ) : Local e Λ w (Ioc 1 R) :=
  ⟨X.u,X.q,fun _ hr => X.du _ hr.1,fun _ hr => X.dq _ hr.1⟩

lemma anchor : (2:ℝ) ∈ Ioc 1 R := ⟨by norm_num,by linarith [h.large]⟩

lemma transfer (Λ w : ℝ) :
    α*Green.transfer E Λ (α*w) = Green.transfer e Λ w := by
  let X := basis E Λ 0 1 (α*w)
  let Y := basis e Λ 0 1 w
  let Z := h.pull X
  let T := restrict Y R
  let U := (Z.mix Z α 0).restrict (show Icc (2:ℝ) 3 ⊆ Ioc 1 R from
    fun _ hr => ⟨lt_of_lt_of_le (by norm_num) hr.1,hr.2.trans (by linarith [h.large])⟩)
  let V := T.restrict (show Icc (2:ℝ) 3 ⊆ Ioc 1 R from
    fun _ hr => ⟨lt_of_lt_of_le (by norm_num) hr.1,hr.2.trans (by linarith [h.large])⟩)
  obtain ⟨hx,hx'⟩ := basis_start E Λ 0 1 (α*w)
  obtain ⟨hy,hy'⟩ := basis_start e Λ 0 1 w
  have hp := h.positive
  have hu : U.u 2 = V.u 2 := by simp [U,V,T,Z,X,Y,Local.restrict,Local.mix,pull,restrict,hx,hy]
  have hq : U.q 2 = V.q 2 := by
    simp [U,V,T,Z,X,Y,Local.restrict,Local.mix,pull,restrict,hx',hy',hp.ne']
  have he := (U.unique V (convex_Icc 2 3) (by norm_num) (r := 3) (by norm_num) hu hq
    (a := 3/2) (b := 4) (by norm_num) (by norm_num)
    (fun s hs => ⟨by linarith [hs.1],by linarith [hs.2]⟩)).1
  change α*X.u 3+0*X.u 3 = Y.u 3 at he
  rw [zero_mul,add_zero] at he
  change α*|X.u 3| = |Y.u 3|
  rw [← he,abs_mul,abs_of_pos hp]

lemma decompose (z : Scattering e Λ w B) (X : Mode E Λ (α*w)) (hw : 0 < w) :
    ∃ a b, ∀ r ∈ Ioc 1 R,
      X.u r = a*z.re.u r+b*z.im.u r ∧ X.q r = α*(a*z.re.q r+b*z.im.q r) := by
  let U := h.pull X
  let F := restrict z.re R
  let G := restrict z.im R
  refine ⟨U.W G 2/w,F.W U 2/w,?_⟩
  intro r hr
  rw [← Transfer.constant_of_deriv (convex_Ioc _ _) (U.dW G) hr h.anchor,
    ← Transfer.constant_of_deriv (convex_Ioc _ _) (F.dW U) hr h.anchor]
  have he := z.flux r hr.1
  have hp := h.positive
  unfold Mode.flux at he
  simp only [U,F,G,pull,restrict,Local.W]
  constructor <;> field_simp
  · linear_combination -α*X.u r*he
  · linear_combination -X.q r*he

lemma coeff (z : Scattering e Λ w B) (X : Mode E Λ (α*w)) {a b : ℝ}
    (hu : ∀ r ∈ Ioc 1 R,
      X.u r = a*z.re.u r+b*z.im.u r ∧ X.q r = α*(a*z.re.q r+b*z.im.q r))
    (ht : Tendsto X.left (𝓝[>] 1) (𝓝 ((α*w)^2))) (hw : 0 < w) : a^2+b^2 = 1 := by
  obtain ⟨hx,hy,hd⟩ := z.inner_form
  have he := (((hx.const_mul (a^2)).add (hd.const_mul (2*a*b))).add
    (hy.const_mul (b^2))).const_mul (α^2)
  have hh : Tendsto X.left (𝓝[>] 1) (𝓝 (α^2*(a^2*w^2+2*a*b*0+b^2*w^2))) := by
    refine he.congr' ?_
    filter_upwards [Ioc_mem_nhdsGT (show 1 < R by linarith [h.large])] with r hr
    rw [← Mode.mix_left]
    simp only [Mode.left,Mode.v,Mode.mix,(hu r hr).1,(hu r hr).2]
    ring
  apply mul_right_cancel₀ (pow_pos (mul_pos h.positive hw) 2).ne'
  linarith [tendsto_nhds_unique hh ht]

/-- The two horizon-normalized pairs differ by a rotation after rescaling. -/
theorem match_energy (z : Scattering e Λ w B) (q : Scattering E Λ (α*w) C)
    (hw : 0 < w) (hr : r ∈ Ioc 1 R) :
    q.re.right r + q.im.right r = α^2*(z.re.right r+z.im.right r) := by
  obtain ⟨a,b,ha⟩ := h.decompose z q.re hw
  obtain ⟨c,d,hc⟩ := h.decompose z q.im hw
  have he := h.coeff z q.re ha q.inner_form.1 hw
  have hf := h.coeff z q.im hc q.inner_form.2.1 hw
  have hi : a*d-b*c = 1 := by
    have hu := z.flux r hr.1
    have hv := q.flux r hr.1
    unfold Mode.flux at hu hv
    rw [(ha r hr).1,(ha r hr).2,(hc r hr).1,(hc r hr).2] at hv
    apply mul_right_cancel₀ (mul_pos h.positive hw).ne'
    linear_combination hv - α*(a*d-b*c)*hu
  have h₁ : a = d := by nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
  have h₂ : c = -b := by nlinarith [sq_nonneg (a-d),sq_nonneg (b+c)]
  subst d
  subst c
  have hy : q.re.y r = a*z.re.y r+b*z.im.y r := by
    rw [Mode.y,(ha r hr).1]; unfold Mode.y; ring
  have hy' : q.im.y r = -b*z.re.y r+a*z.im.y r := by
    rw [Mode.y,(hc r hr).1]; unfold Mode.y; ring
  have hp : q.re.p r = α*(a*z.re.p r+b*z.im.p r) := by
    rw [Mode.p,(ha r hr).1,(ha r hr).2,(h.metric r ⟨hr.1.le,hr.2⟩).2]; unfold Mode.p; ring
  have hp' : q.im.p r = α*(-b*z.re.p r+a*z.im.p r) := by
    rw [Mode.p,(hc r hr).1,(hc r hr).2,(h.metric r ⟨hr.1.le,hr.2⟩).2]; unfold Mode.p; ring
  unfold Mode.right
  rw [hy,hy',hp,hp']
  linear_combination α^2*(z.re.p r^2+z.im.p r^2+w^2*(z.re.y r^2+z.im.y r^2))*he

end Inside
end HawkingRadiation.Freedom
