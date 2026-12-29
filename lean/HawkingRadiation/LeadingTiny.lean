import HawkingRadiation.LeadingSplit
import HawkingRadiation.ImpedanceReal

/-!
# The tiny-wall limits in the resolvent comparison

Divide the positive left mode by its value at d before applying the
dyadic estimates. The terminal velocity controls the left load divided
by d², just the factor needed against the square of the free pole.
-/

open Filter Set Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.Leading

open Transfer Heat.Slab
open HawkingRadiation.Uniform.Weyl (Segment segment)

def inverse (g : ℝ → ℝ) (r : ℝ) := (g r)⁻¹

def normalized (a d : ℝ) (g : ℝ → ℝ) (x r : ℝ) :=
  phi a (inverse g) r x / phi a (inverse g) d x

def velocity (a d : ℝ) (g : ℝ → ℝ) (x r : ℝ) :=
  flux a (inverse g) r x / phi a (inverse g) d x / r^2

variable {a b d B θ x t ε : ℝ} {g M : ℝ → ℝ}

theorem imaginary_pair (hg : Speed g t) (ha : t < a) (hd : a ≤ d) (hx : 0 < x) :
    InnerPair g (1+x) a d (normalized a d g x) (velocity a d g x) := by
  have s : Segment a d (inverse g) := segment hg ha hd
  have hφ := phi_positive s (right_mem_Icc.mpr hd) hx
  have he (r : ℝ) (hr : 0 < r) :
      r^2 * velocity a d g x r = flux a (inverse g) r x / phi a (inverse g) d x :=
    mul_div_cancel₀ _ (sq_pos_of_pos hr).ne'
  refine ⟨(s.cleftU x).div_const _,?_,?_,?_⟩
  · exact ((s.cleftQ x).div_const (phi a (inverse g) d x)).congr
      (fun r hr => he r (hg.radius_pos (ha.trans_le hr.1)))
  · intro r hr
    have hp := hg.pos (ha.trans hr.1)
    have h₀ : 0 ≤ velocity a d g x r := div_nonneg
      (div_nonneg (s.left_positive hx (Ioo_subset_Icc_self hr)).2 hφ.le) (sq_nonneg _)
    have h₁ : HasDerivAt (normalized a d g x) (velocity a d g x r / g r) r := by
      apply ((s.dleftU x hr).div_const (phi a (inverse g) d x)).congr_deriv
      unfold velocity flux inverse; ring
    refine ⟨_,h₁,?_⟩
    rw [abs_div,abs_of_pos hp]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_right hx.le)) hp.le
  intro r hr
  have hp := hg.pos (ha.trans hr.1)
  have hr₀ := hg.radius_pos (ha.trans hr.1)
  have h₁ : HasDerivAt (fun y => y^2 * velocity a d g x y)
      (x*r^2/g r * normalized a d g x r) r := by
    refine (((s.dleftQ hx hr).div_const (phi a (inverse g) d x)).congr_deriv ?_
      ).congr_of_eventuallyEq ?_
    · unfold normalized phi inverse; ring
    filter_upwards [eventually_gt_nhds hr₀] with z hz
    exact he z hz
  have h₀ : 0 < normalized a d g x r :=
    div_pos (phi_positive s (Ioo_subset_Icc_self hr) hx) hφ
  have hu : normalized a d g x r ≤ 1 := (div_le_one hφ).mpr
    (phi_mono s hx (Ioo_subset_Icc_self hr) (right_mem_Icc.mpr hd) hr.2.le)
  refine ⟨_,h₁,?_⟩
  rw [abs_of_pos (by positivity)]
  exact (mul_le_of_le_one_right (by positivity) hu).trans
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (sq_nonneg _)) hp.le)

theorem imaginary_bound (hg : Speed g t) {j n : ℕ} (ht : t < start n)
    (hj : j ≤ n) (hx : 0 < x) :
    |1-1/phi (dyad n) (inverse g) (dyad j) x| ≤ 8*(1+x)^2*innerSquares g j n ∧
    (load (dyad n) (inverse g) (dyad j) x / dyad j^2)^2 ≤ 8*(1+x)^2*innerSquares g j n := by
  have ha := ht.trans_le (dyad_anti (Nat.le_succ n))
  have hd := dyad_anti hj
  have hp := phi_positive (segment hg ha hd) (right_mem_Icc.mpr hd) hx
  have h := imaginary_pair hg ha hd hx
  have h₁ := h.field_change hg ht (by positivity) hj (right_mem_Icc.mpr hd)
  have h₂ := h.flux_control hg ht (by positivity) hj
  have he : phi (dyad n) (inverse g) (dyad j) x ≠ 0 := hp.ne'
  simpa only [normalized,velocity,load,phi_start,flux_start,div_self he,zero_div,
    zero_pow (by decide : 2 ≠ 0),zero_add] using And.intro h₁ h₂


theorem model_correction {v : ℝ → ℝ} {G : ℝ → ℝ → ℝ}
    (h : Split a d B θ (phi a v) G (joined a d v M) M) (hB : 0 < B) (hθ : θ ≤ 1)
    (s : Segment a d v) (hd : d ≤ 1) (hx : 0 < x) :
    |joined a d v M x - M x| ≤ (load a v d x/d^2)*(1+amount B)^2 := by
  have ha := s.left.trans_le s.order
  have hm : 0 ≤ M x - flat d x := h.larger [] x hx
  have hf : 0 < flat d x := by unfold flat; positivity
  have hp := hf.trans_le (sub_nonneg.mp hm)
  have hl := (load_bernstein s (right_mem_Icc.mpr s.order)).1 x hx
  have h₀ := amount_pos hB
  have h₁ : d * flat d x ≤ 1 := by
    unfold flat
    rw [← mul_div_assoc,mul_one,div_le_one (by positivity)]
    exact le_mul_of_one_le_right ha.le (le_add_of_nonneg_right (by positivity))
  have h₂ : d * M x ≤ 1+amount B := by
    have hu := (h.upper x hx).trans (mul_le_of_le_one_left h₀.le hθ)
    linarith only [mul_le_mul_of_nonneg_left hu ha.le,h₁,mul_le_of_le_one_left h₀.le hd]
  have hw : M x - joined a d v M x =
      load a v d x * M x^2 / (1 + load a v d x * M x) := by
    unfold joined; field_simp; ring
  rw [abs_sub_comm,hw,abs_of_nonneg (by positivity)]
  refine (div_le_self (by positivity) (le_add_of_nonneg_right (by positivity))).trans ?_
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_pos ha hp).le h₂ 2) hl
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [h₃]

variable {e : ℕ → Exterior} {t : ℕ → ℝ} {J : ℕ → ℕ}

def tinyPhi (e : ℕ → Exterior) (t : ℕ → ℝ) (J : ℕ → ℕ) (n : ℕ) :=
  phi (dyad (J n)) (inverse (thermal (e n) (t n)))

theorem tiny_phi (h : TinyWall e t J) (hx : 0 < x) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, |tinyPhi e t J n (dyad j) x-1| ≤ ε := by
  have hε' : 0 < ε/(1+ε) := by positivity
  filter_upwards [h.small (by positivity : 0 < 1+x) hε'] with j hj
  filter_upwards [hj] with n hn
  have hg := thermal_speed (e n) (h.positive n)
  have hs := segment hg (h.inside n) (dyad_anti hn.1)
  have hh : 1 ≤ tinyPhi e t J n (dyad j) x :=
    (hs.left_positive hx (right_mem_Icc.mpr hs.order)).1
  have hp := zero_lt_one.trans_le hh
  have hu : 1 - 1/tinyPhi e t J n (dyad j) x ≤ ε/(1+ε) :=
    ((le_abs_self _).trans (imaginary_bound hg (h.outside n) hn.1 hx).1).trans hn.2
  rw [abs_of_nonneg (sub_nonneg.mpr hh)]
  field_simp at hu
  linarith only [hu]

theorem tiny_correction (h : TinyWall e t J) (hB : 0 < B) (hθ : θ ≤ 1) (hx : 0 < x)
    (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ {G : ℝ → ℝ → ℝ} {M : ℝ → ℝ},
      let a := dyad (J n)
      let v := inverse (thermal (e n) (t n))
      Split a (dyad j) B θ (phi a v) G (joined a (dyad j) v M) M →
      |joined a (dyad j) v M x - M x| ≤ ε := by
  have ha := amount_pos hB
  let δ := ε/(1+amount B)^2
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [h.small (by positivity : 0 < 1+x) (sq_pos_of_pos hδ),
    dyad_limit.eventually_lt_const zero_lt_one] with j hj hd
  filter_upwards [hj] with n hn G M
  intro a v hs
  have hg := thermal_speed (e n) (h.positive n)
  have hh := (imaginary_bound hg (h.outside n) hn.1 hx).2.trans hn.2
  apply le_trans (model_correction hs hB hθ (segment hg (h.inside n) (dyad_anti hn.1)) hd.le hx)
  rw [← le_div_iff₀ (by positivity)]
  exact (abs_le_of_sq_le_sq' hh hδ.le).2

end HawkingRadiation.Leading
