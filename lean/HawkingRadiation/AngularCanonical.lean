import HawkingRadiation.AngularMeasurable
import HawkingRadiation.AngularAttainment

/-! # Canonical angular scattering

Normalize the limiting horizon Gram matrix by a triangular change of
basis. The Wronskian fixes the determinant, so no nondegeneracy or
choice of phase must be postulated. -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Angular

open HawkingRadiation.Uniform

namespace Mode
variable {e : Exterior} {Λ w : ℝ} (X Y : Mode e Λ w)

def dotL (r : ℝ) := X.v r*Y.v r+w^2*X.u r*Y.u r

theorem mix_left (c d r : ℝ) :
    (X.mix Y c d).left r =
      c^2*X.left r+2*c*d*X.dotL Y r+d^2*Y.left r := by
  simp only [left,dotL,v,mix]
  ring

theorem gram_det (r : ℝ) :
    X.left r*Y.left r - (X.dotL Y r)^2 = w^2*(X.flux Y r)^2/r^4 := by
  simp only [left,dotL,v,flux]
  ring

end Mode

variable {e : Exterior} {Λ w : ℝ} {X Y : Family e Λ}

def dot (X Y : Family e Λ) (w : ℝ) :=
  (innerEnergy (combine X Y (fun _ => 1) (fun _ => 1)) w -
    innerEnergy X w-innerEnergy Y w)/2

lemma dot_limit (X Y : Family e Λ) (hw : 0 < w) :
    Tendsto ((X w).dotL (Y w)) (𝓝[>] 1) (𝓝 (dot X Y w)) := by
  refine ((((inner_limit (combine X Y (fun _ => 1) (fun _ => 1)) hw).sub
    (inner_limit X hw)).sub (inner_limit Y hw)).div_const 2).congr ?_
  intro r
  simp only [combine,Mode.mix_left]
  ring

lemma Measured.dot {X Y : Family e Λ} (hx : Measured X) (hy : Measured Y) :
    Measurable (Angular.dot X Y) :=
  ((((hx.combine hy measurable_const measurable_const).inner).sub hx.inner).sub
    hy.inner).div_const _

def regular (X : Family e Λ) : Family e Λ :=
  combine X X (fun w => w/√(innerEnergy X w)) (fun _ => 0)

def conjugate (X Y : Family e Λ) : Family e Λ :=
  combine X Y (fun w => -(dot X Y w)/√(innerEnergy X w)) (fun w => √(innerEnergy X w))

lemma Measured.regular (hx : Measured X) : Measured (Angular.regular X) :=
  hx.combine hx (measurable_id.div hx.inner.sqrt) measurable_const

lemma Measured.conjugate (hx : Measured X) (hy : Measured Y) :
    Measured (Angular.conjugate X Y) :=
  hx.combine hy ((hx.dot hy).neg.div hx.inner.sqrt) hx.inner.sqrt

def fullEnergy (X Y : Family e Λ) (w : ℝ) :=
  outerEnergy (regular X) w + outerEnergy (conjugate X Y) w

theorem normalize (hw : 0 < w) (hf : ∀ r, 1 < r → (X w).flux (Y w) r = 1) :
    Nonempty (Scattering e Λ w (fullEnergy X Y w)) := by
  let A := innerEnergy X w
  let B := innerEnergy Y w
  let C := dot X Y w
  have ha := inner_limit X hw
  have hb := inner_limit Y hw
  have hc := dot_limit X Y hw
  have hdet : A*B-C^2 = w^2 := by
    have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hu := (tendsto_const_nhds (x := w^2)).div (hr.pow 4) (by norm_num)
    rw [one_pow,div_one] at hu
    refine tendsto_nhds_unique ((ha.mul hb).sub (hc.pow 2)) (hu.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr'
    change w^2/r^4 = _
    rw [Mode.gram_det,hf r hr',one_pow,mul_one]
  have hA : 0 < A := by
    have hh : 0 ≤ A := ge_of_tendsto ha (.of_forall fun _ => by unfold Mode.left; positivity)
    by_contra! h
    rw [h.antisymm hh] at hdet
    nlinarith [sq_pos_of_pos hw,sq_nonneg C]
  let s := √A
  have hs : 0 < s := sqrt_pos.mpr hA
  have hs' : s^2 = A := sq_sqrt hA.le
  let c := -C/s
  have he : c^2*A+2*c*s*C+s^2*B = w^2 := by
    unfold c
    rw [← hdet,← hs']
    field_simp
    ring
  have h₁ : Tendsto (regular X w).left (𝓝[>] 1) (𝓝 (w^2)) := by
    have hu := ha.const_mul ((w/s)^2)
    rw [show (w/s)^2 * innerEnergy X w = w^2 by change _ * A = _; rw [← hs']; field_simp] at hu
    refine hu.congr fun r => ?_
    rw [regular,combine,Mode.mix_left]
    change (w/s)^2 * _ = (w/s)^2 * _ + _ + _
    ring
  have h₂ : Tendsto (conjugate X Y w).left (𝓝[>] 1) (𝓝 (w^2)) := by
    rw [← he]
    refine (((ha.const_mul (c^2)).add (hc.const_mul (2*c*s))).add
      (hb.const_mul (s^2))).congr fun r => ?_
    exact ((X w).mix_left (Y w) c s r).symm
  refine ⟨⟨regular X w,conjugate X Y w,?_,?_,
    (outer_limit (regular X) hw).add (outer_limit (conjugate X Y) hw)⟩⟩
  · intro r hr
    have hu := hf r hr
    unfold Mode.flux at hu
    change ((X w).mix (X w) (w/s) 0).flux ((X w).mix (Y w) c s) r = w
    simp only [Mode.flux,Mode.mix]
    field_simp
    linear_combination w*s*hu
  · simpa only [two_mul] using h₁.add h₂

def energy (e : Exterior) (Λ : ℝ) :=
  fullEnergy (basis e Λ 1 0) (basis e Λ 0 1)

lemma scattering (e : Exterior) (Λ : ℝ) (hw : 0 < w) :
    Nonempty (Scattering e Λ w (energy e Λ w)) := by
  apply normalize hw
  intro r hr
  rw [Mode.flux_eq _ _ (by norm_num : (1:ℝ) < 2) hr,Mode.flux,
    (basis_start e Λ 1 0 w).1,(basis_start e Λ 1 0 w).2,
    (basis_start e Λ 0 1 w).1,(basis_start e Λ 0 1 w).2]
  norm_num

lemma energy_measurable (e : Exterior) (Λ : ℝ) : Measurable (energy e Λ) := by
  have hx := measured_basis e Λ 1 0
  have hy := measured_basis e Λ 0 1
  exact hx.regular.outer.add (hx.conjugate hy).outer

def spectrum (e : Exterior) : Spectrum where
  Γ l w := 4*w^2/(energy e (eigen l) w + 2*w^2)
  nonneg l _ w hw := by
    obtain ⟨z⟩ := scattering e (eigen l) hw
    have hh : 0 < energy e (eigen l) w := (by positivity : 0 < 2*w^2).trans_le z.lower
    positivity
  measurable l _ :=
    (show Measurable (fun w : ℝ => 4*w^2) by fun_prop).div
      ((energy_measurable e (eigen l)).add (by fun_prop))

theorem physical (e : Exterior) : Physical e (spectrum e) :=
  fun l _ _ hw => ⟨_,scattering e (eigen l) hw,rfl⟩

theorem transmission_range (e : Exterior) (l : ℕ) (hw : 0 < w) :
    (spectrum e).Γ l w ∈ Ioc (0:ℝ) 1 := by
  obtain ⟨z⟩ := scattering e (eigen l) hw
  have hh : 0 < energy e (eigen l) w := (by positivity : 0 < 2*w^2).trans_le z.lower
  refine ⟨div_pos (by positivity : 0 < 4*w^2) (by positivity : 0 < energy e (eigen l) w+2*w^2),
    (div_le_one (by positivity : 0 < energy e (eigen l) w+2*w^2)).mpr ?_⟩
  linarith [z.lower]

def power : Exterior → ℝ := totalP spectrum

theorem power_ge (e : Exterior) :
    luminosity (exteriorSpectrum e) ≤ power e := total_ge spectrum e

theorem power_nonneg (e : Exterior) :
    0 ≤ power e - luminosity (exteriorSpectrum e) := total_nonneg spectrum e

theorem reference_finite : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    (∀ w, 0 < w → Summable (term (spectrum (reference τ)) w)) ∧
    IntegrableOn (fun k => higher (spectrum (reference τ))
      (horizonScale (reference τ)*k)*weight k) (Ioi 0) := by
  filter_upwards [reference_matching] with τ h
  obtain ⟨δ,μ,hm⟩ := h
  have hb := (physical (reference τ)).bound hm
  exact ⟨fun _ hw => hb.summable hw,hb.integrable (constant_nonneg _)⟩

theorem power_quartic : ∀ᶠ τ in 𝓝[>] (0:ℝ),
    power (reference τ)-luminosity (exteriorSpectrum (reference τ)) ≤
      factor*constant (AStar/2)*τ^4*budget :=
  reference_quartic (Γ := spectrum) (.of_forall fun _ => physical _)

theorem power_limit :
    Tendsto (fun τ => (power (reference τ)-luminosity (exteriorSpectrum (reference τ)))/τ^2)
      (𝓝[>] 0) (𝓝 0) :=
  reference_limit (Γ := spectrum) (.of_forall fun _ => physical _)

end HawkingRadiation.Angular
