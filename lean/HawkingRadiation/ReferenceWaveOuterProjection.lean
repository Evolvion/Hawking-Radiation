import HawkingRadiation.ReferenceWaveOuterFlux

/-! # The projected first variation in the near zone

The free projection cancels the zeroth order propagation. Subtract
the first-order polynomial *before* estimating its derivative. Its
integral supplies the coefficient 5/6. The logarithm of r/a in
the error has an integrable moment, even for a shrinking cut.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

variable {a k m r x : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}

def force (k : ℝ) := 6*k^4+2*k^3
def mismatch (k a r : ℝ) :=
  k^2*a^2*(3+10*log (r/a)) + a*force k*r^2

private theorem trig {R S : ℝ} (hk : 0 < k) (ha : 0 < a) (hx : 0 < x)
    (hr : x ≤ r) (hr' : r ≤ 1) (hR : |R+k/3| ≤ 8*k*a/x+4*k^3*x^2)
    (hS : |S-1| ≤ 2*a/x+2*k^2*x^2) :
    |k*x*R*cos (k*(r-x))+(R-k*S)*sin (k*(r-x))-k^2*(x-4*r/3)| ≤
      10*k^2*a*r/x + force k*r^2 := by
  let p := k*(r-x)
  have hp : 0 ≤ p := mul_nonneg hk.le (sub_nonneg.mpr hr)
  have hu : p ≤ k*r := mul_le_mul_of_nonneg_left (sub_le_self _ hx.le) hk.le
  have hr₀ := hx.trans_le hr
  have hs : |sin p| ≤ p := (abs_sin_le_abs).trans_eq (abs_of_nonneg hp)
  have h₁ : |(R+k/3)*(k*x*cos p+sin p)| ≤ (8*k*a/x+4*k^3*x^2)*(k*r) := by
    rw [abs_mul]
    refine mul_le_mul hR ((abs_add_le ..).trans ?_) (abs_nonneg _) (by positivity)
    rw [abs_mul,abs_of_pos (mul_pos hk hx)]
    unfold p at hs ⊢
    linarith only [hs,mul_le_of_le_one_right (mul_pos hk hx).le (abs_cos_le_one (k*(r-x)))]
  have h₂ : |k*(S-1)*sin p| ≤ k*(2*a/x+2*k^2*x^2)*(k*r) := by
    rw [abs_mul,abs_mul,abs_of_pos hk]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hS hk.le) (hs.trans hu) (abs_nonneg _)
      (by positivity)
  have h₃ : |k^2*x/3*(cos p-1)| ≤ k^2*r/3*(k*r) := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < k^2*x/3)]
    exact mul_le_mul (by gcongr) ((cos_linear hp).trans hu) (abs_nonneg _) (by positivity)
  have h₄ : |4*k/3*(sin p-p)| ≤ 4*k/3*(k*r)^2 := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 4*k/3)]
    exact mul_le_mul_of_nonneg_left ((sin_linear hp).trans
      (pow_le_pow_left₀ hp hu 2)) (by positivity)
  have he : k*x*R*cos p+(R-k*S)*sin p-k^2*(x-4*r/3) =
      (R+k/3)*(k*x*cos p+sin p) - k*(S-1)*sin p -
      k^2*x/3*(cos p-1) - 4*k/3*(sin p-p) := by unfold p; ring
  change |k*x*R*cos p+(R-k*S)*sin p-k^2*(x-4*r/3)| ≤ _
  rw [he]
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add h₁ h₂)) h₃)) h₄).trans ?_)
  have hv := mul_le_mul_of_nonneg_left
    ((pow_le_pow_left₀ hx.le hr 2).trans (by nlinarith : r^2 ≤ r))
    (show 0 ≤ k^4*r by positivity)
  unfold force
  simp only [div_eq_mul_inv]
  linarith only [hv,show 0 ≤ k^3*r^2 by positivity]

def project (w : Wave (schwarzschild m) k (Ioi m)) (r x : ℝ) :=
  x*w.u x*cos (k*(r-x)) + (w.u x/k + x*w.v x)*sin (k*(r-x))

def polynomial (m k r x : ℝ) := m*k^2*(x^2/2 - 4*r*x/3)

private theorem boundary (ha : 0 < a) (hk : 0 < k) (hr : a ≤ r) :
    |a*cos (k*(r-a)) + 1/k*sin (k*(r-a)) - r*sinc (k*r)| ≤ k^2*a^2*r := by
  let F (z : ℝ) := z*cos (k*(r-z)) + 1/k*sin (k*(r-z))
  have hr₀ := ha.trans_le hr
  have hh := varying (F := F) (C := k^2*a*r) ha.le fun z hz => by
    have hh := ((hasDerivAt_id' z).const_sub r).const_mul k
    refine ⟨k*z*sin (k*(r-z)),?_,?_⟩
    · apply (((hasDerivAt_id' z).fun_mul hh.cos).fun_add
        (hh.sin.const_mul (1/k))).congr_deriv
      field_simp
      ring
    · have hp := mul_nonneg hk.le (sub_nonneg.mpr (hz.2.trans hr))
      rw [abs_mul,abs_of_nonneg (mul_nonneg hk.le hz.1)]
      have hs := (abs_sin_le_abs (x := k*(r-z))).trans_eq (abs_of_nonneg hp)
      exact (mul_le_mul (mul_le_mul_of_nonneg_left hz.2 hk.le)
        (hs.trans (mul_le_mul_of_nonneg_left (sub_le_self _ hz.1) hk.le))
        (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have he : F 0 = r*sinc (k*r) := by
    simp only [F,zero_mul,zero_add,sub_zero,sinc_of_ne_zero (mul_pos hk hr₀).ne']
    field_simp
  rw [he] at hh
  exact hh.trans_eq (by ring)

namespace Cut
variable (h : Cut w a)
include h

theorem dproject (hx : a ≤ x) (r : ℝ) :
    HasDerivAt (project w r)
      (m*(k*x*(w.v x/(x-m))*cos (k*(r-x)) +
        (w.v x/(x-m)-k*(x*w.u x/(x-m)))*sin (k*(r-x)))) x := by
  have hx' := h.inside.trans_le hx
  have hx₀ := h.pos.trans_le hx
  have hk := h.positive
  have hm := sub_pos.mpr hx'
  have hd := ((hasDerivAt_id' x).const_sub r).const_mul k
  apply ((((hasDerivAt_id' x).fun_mul (w.du hx')).fun_mul hd.cos).fun_add
    ((((w.du hx').div_const k).fun_add ((hasDerivAt_id' x).fun_mul
      (w.dv hx' hx₀))).fun_mul hd.sin)).congr_deriv
  unfold schwarzschild
  field_simp
  ring

theorem local_variation (hr : a ≤ r) (hr' : r ≤ 1) :
    |w.u r - sinc (k*r) + 5/6*k^2*m*r| ≤ mismatch k a r := by
  have hk := h.positive
  have ha := h.pos
  have hm := h.mass
  have hr₀ := ha.trans_le hr
  let F (x : ℝ) := project w r x - polynomial m k r x
  let G (x : ℝ) := 10*k^2*a^2*r*log x + a*force k*r^2*x
  have hf : 0 ≤ force k := by unfold force; positivity
  have hh := compare (F := F) (G := G) hr fun x hx => by
    have hp := ha.trans_le hx.1
    have hi := hasDerivAt_id' x
    have hu : HasDerivAt (polynomial m k r) (m*k^2*(x-4*r/3)) x := by
      apply ((((hi.fun_pow 2).div_const 2).fun_sub ((hi.const_mul (4*r)).div_const 3)).const_mul
        (m*k^2)).congr_deriv
      norm_num
    refine ⟨_,10*k^2*a^2*r/x+a*force k*r^2,(h.dproject hx.1 r).fun_sub hu,?_,?_⟩
    · apply (((hasDerivAt_log hp.ne').const_mul (10*k^2*a^2*r)).fun_add
        (hi.const_mul (a*force k*r^2))).congr_deriv
      ring
    · rw [mul_assoc m (k^2),← mul_sub,abs_mul,abs_of_nonneg hm]
      have ht := trig hk ha hp hx.2 hr' (h.ratios hx.1).1 (h.ratios hx.1).2
      exact (mul_le_mul h.inside.le ht (abs_nonneg _) ha.le).trans_eq (by ring)
  have h₀ : |project w r a-r*sinc (k*r)| ≤ k^2*a^2*r := by
    simpa only [project,h.wall.1,h.wall.2,mul_one,mul_zero,add_zero] using boundary ha hk hr
  have h₁ : |polynomial m k r a| ≤ 2*k^2*a^2*r := by
    have h₂ := mul_le_mul_of_nonneg_left h.inside.le
      (show 0 ≤ k^2*r*a by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hr (show 0 ≤ m*k^2*a by positivity)
    rw [polynomial,abs_le]
    constructor <;> linarith only [h₂,h₃,
      show 0 ≤ m*k^2*r*a by positivity,show 0 ≤ m*k^2*a^2 by positivity]
  have h₂ : F r = r*(w.u r+5/6*k^2*m*r) := by
    simp only [F,project,polynomial,sub_self,mul_zero,sin_zero,cos_zero,mul_one,add_zero]
    ring
  have h₃ : |F a - r*sinc (k*r)| ≤ 3*k^2*a^2*r := by
    rw [show F a - r*sinc (k*r) =
      (project w r a-r*sinc (k*r))-polynomial m k r a by unfold F; ring]
    exact (abs_sub ..).trans ((add_le_add h₀ h₁).trans_eq (by ring))
  have h₄ := (abs_sub_le (F r) (F a) (r*sinc (k*r))).trans (add_le_add hh h₃)
  rw [h₂,show r*(w.u r+5/6*k^2*m*r)-r*sinc (k*r) =
    r*(w.u r - sinc (k*r)+5/6*k^2*m*r) by ring,abs_mul,abs_of_pos hr₀] at h₄
  apply le_of_mul_le_mul_left _ hr₀
  refine h₄.trans ?_
  unfold G mismatch
  rw [log_div hr₀.ne' ha.ne']
  linarith only [show 0 ≤ a^2*force k*r^2 by positivity]

end Cut
end HawkingRadiation.ReferenceWave.Outer
