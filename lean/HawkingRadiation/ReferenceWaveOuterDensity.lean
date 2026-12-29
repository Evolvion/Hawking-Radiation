import HawkingRadiation.ReferenceWaveOuterProjection

/-! # The 11/3 logarithm in the Schwarzschild wall integral

The 5 from the variation of the squared field and the −4/3 from
the radial weight combine to give the logarithmic density. Keep
the singular weight of the moving wall error separate.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Outer
open Transfer

variable {a k m r : ℝ} {w : Wave (schwarzschild m) k (Ioi m)}

def flat (k r : ℝ) := 3*(1-sinc (k*r)^2)/r^2

def drift (k m : ℝ) := 11/3*k^2*m

def bounded (k : ℝ) := 6*force k + 5*k^4 + 12*k^3
def rem (k a r : ℝ) := k^2*a^2*(25+60*log (r/a))/r^2 + a*bounded k

theorem flat_integrable (hk : 0 < k) : IntegrableOn (flat k) (Ioi 0) := by
  by_contra hn
  have hh : (∫ r in Ioi 0, flat k r) = π*k := Schwarzschild.flat_scaled hk
  rw [integral_undef hn] at hh
  exact (mul_pos pi_pos hk).ne hh

theorem flat_bound (hk : 0 < k) (hr : 0 < r) : |flat k r| ≤ 6*k^2 := by
  have he := (sinc_local (mul_pos hk hr)).1
  have hu : |1+sinc (k*r)| ≤ 2 := (abs_add_le ..).trans
    (by linarith [abs_one (α := ℝ),abs_sinc_le_one (k*r)])
  rw [flat,abs_div,abs_of_pos (sq_pos_of_pos hr),div_le_iff₀ (sq_pos_of_pos hr),
    show 1 - sinc (k*r)^2 = (1+sinc (k*r))*(1-sinc (k*r)) by ring,abs_mul,abs_mul,
    abs_sub_comm,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul hu he (abs_nonneg _) (by norm_num))
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

namespace Cut
variable (h : Cut w a)
include h

theorem near (hr : a ≤ r) (hr' : r ≤ 1) :
    |Schwarzschild.weight w r-flat k r-drift k m/r| ≤ rem k a r := by
  have hp := h.pos.trans_le hr
  have ha := h.pos
  have hk := h.positive
  have hm := h.mass
  let f := sinc (k*r)
  let c := 3-4*m/r
  let l := 5/6*k^2*m*r
  have hc : |c| ≤ 3 := by
    have hu : 4*m/r ≤ 3 := (div_le_iff₀ hp).mpr (by linarith [h.gap])
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ (by positivity)
  have hc' : |f + w.u r| ≤ 2 := (abs_add_le ..).trans (by
    linarith only [abs_sinc_le_one (k*r),(h.wall.component_bounds
      (Schwarzschild.speed hm) h.inside hr).1])
  have hs : |f+w.u r-2| ≤ 2*k^2*r^2 := by
    rw [show f+w.u r-2 = (f-1)+(w.u r-1) by ring]
    exact (abs_add_le ..).trans ((add_le_add (sinc_local (mul_pos hk hp)).1
      (h.field hr)).trans_eq (by ring))
  have h₁ : |c*(w.u r-f+l)*(f+w.u r)| ≤ 6*mismatch k a r := by
    have hh := h.local_variation hr hr'
    rw [abs_mul,abs_mul]
    exact (mul_le_mul (mul_le_mul hc hh (abs_nonneg _) (by norm_num)) hc'
      (abs_nonneg _) (mul_nonneg (by norm_num) ((abs_nonneg _).trans hh))).trans_eq (by ring)
  have h₂ : |c*l*(f+w.u r-2)| ≤ 5*k^4*a*r^2 := by
    have hl : 0 ≤ l := by unfold l; positivity
    rw [abs_mul,abs_mul,abs_of_nonneg hl]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hc hl) hs
      (abs_nonneg _) (by positivity)).trans ?_
    have he := (mul_le_of_le_one_right hm hr').trans h.inside.le
    unfold l
    linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ 5*k^4*r^2 by positivity)]
  have h₃ : |8*m/r*l| ≤ 7*k^2*a^2 := by
    unfold l
    rw [abs_of_nonneg (by positivity)]
    rw [show 8*m/r*(5/6*k^2*m*r) = 20/3*k^2*m^2 by field_simp; ring]
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm h.inside.le 2)
      (sq_nonneg k),sq_nonneg (k*a)]
  have h₄ : |4*m/r*(1-f^2-(k*r)^2/3)| ≤ 12*k^3*a*r^2 := by
    rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ 4*m/r)]
    refine (mul_le_mul_of_nonneg_left (sinc_local (mul_pos hk hp)).2 (by positivity)).trans ?_
    exact (show 4*m/r*(3*(k*r)^3) = 12*k^3*m*r^2 by field_simp; ring).trans_le
      (by gcongr; exact h.inside.le)
  have he : (Schwarzschild.weight w r-flat k r-drift k m/r)*r^2 =
      -(c*(w.u r-f+l)*(f+w.u r)) + c*l*(f+w.u r-2) -
      8*m/r*l - 4*m/r*(1-f^2-(k*r)^2/3) := by
    unfold Schwarzschild.weight flat drift c f l
    field_simp
    ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hp)
  rw [← abs_of_pos (sq_pos_of_pos hp),← abs_mul,abs_of_pos (sq_pos_of_pos hp),he]
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add ((abs_neg _).trans_le h₁) h₂)) h₃)) h₄).trans ?_)
  unfold mismatch rem bounded
  field_simp
  exact le_of_eq (by ring)

theorem far (ha : a ≤ 1) (hr : 1 ≤ r) :
    |Schwarzschild.weight w r-flat k r| ≤ a*(144*k+16)/r^2 := by
  have hp := zero_lt_one.trans_le hr
  have hm := h.mass
  have hk := h.positive
  have hr' := ha.trans hr
  have hx := h.pos
  have hf := h.wall.flat_error (Schwarzschild.speed hm) hk h.inside hr' hm
    (fun _ hz => (by norm_num : (1:ℝ)/4 ≤ 1/2).trans (h.floor hz.1))
    (fun z hz => by
      have hp' := hx.trans_le hz.1
      unfold schwarzschild
      field_simp
      linarith)
  have hu := (h.wall.component_bounds (Schwarzschild.speed hm) h.inside hr').1
  have hs : |w.u r+sinc (k*r)| ≤ 2 :=
    (abs_add_le ..).trans (by linarith only [hu,abs_sinc_le_one (k*r)])
  have he : |sinc (k*r)^2-w.u r^2| ≤ 2*(24*a*k+2*a) := by
    rw [abs_sub_comm,sq_sub_sq,abs_mul]
    refine mul_le_mul hs (hf.trans ?_) (abs_nonneg _) (by norm_num)
    exact add_le_add (by gcongr; exact h.inside.le)
      (div_le_self (by positivity) hr)
  have hv : |1-w.u r^2| ≤ 1 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) hu 2
    rw [sq_abs] at hh
    rw [abs_le]
    constructor <;> nlinarith
  rw [Schwarzschild.weight,flat,← sub_div,abs_div,abs_of_pos (sq_pos_of_pos hp)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  rw [show (3-4*m/r)*(1-w.u r^2)-3*(1-sinc (k*r)^2) =
    3*(sinc (k*r)^2-w.u r^2)-4*m/r*(1-w.u r^2) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3),
    abs_of_nonneg (by positivity : 0 ≤ 4*m/r)]
  have hh := (mul_le_of_le_one_right (show 0 ≤ 4*m/r by positivity) hv).trans
    (div_le_self (by positivity) hr)
  linarith only [he,hh,h.inside.le]

end Cut
end HawkingRadiation.ReferenceWave.Outer
