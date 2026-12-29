import HawkingRadiation.DensityCoreAnchor

/-! # A common speed floor on the fixed radial interval -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

variable {ρ a x : ℝ} {e : Exterior}

private theorem estimate_floor (h : x ∈ Icc (101/100) ρ) (hr : 3 ≤ x)
    (hm : e.Mg ρ ≤ 5/2) : 1/100000 ≤ e.f x := by
  have hx : 1 ≤ x := by linarith
  have hs := (e.mass_mono hx (hx.trans h.2) h.2).trans
    ((e.M_le_Mg (hx.trans h.2)).trans hm)
  unfold Exterior.M at hs
  by_contra! hbad
  nlinarith

private theorem rn_floor {l d : ℝ} (hl : l ∈ Icc (59/100 : ℝ) (63/100))
    (hd : d ∈ Ioc (0 : ℝ) (1/4)) (hx : 101/100 ≤ x) (hx' : x ≤ 3) :
    1/100000 ≤ (Layer.exterior hl hd).f x := by
  have hp : 0 < x := by linarith
  change _ ≤ Layer.Fr l d x
  rw [(Layer.core_region hl hd hp hx').1,Layer.RN]
  have hh : 1/101 ≤ 1-1/x := by field_simp; linarith
  have hu : 1/x ≥ (1-d)/x := div_le_div_of_nonneg_right (by linarith [hd.1]) hp.le
  exact le_trans (show (1:ℝ)/100000 ≤ (1/101)*(1/101) by norm_num)
    (mul_le_mul hh (by linarith) (by norm_num) (by linarith))

def floorValue := (AStar/2)/100000

theorem floorValue_pos : 0 < floorValue := div_pos (half_pos AStar_pos) (by norm_num)

theorem reference_floor (hρ : 60 ≤ ρ) :
    ∀ᶠ τ in 𝓝[>] (0:ℝ), Floor ρ floorValue (reference τ) := by
  have ht : Tendsto (fun τ : ℝ => τ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  obtain ⟨K,_,hk⟩ := reference_rates (ρ := ρ) (by linarith)
  have he := (ht.pow 2).const_mul K
  norm_num at he
  filter_upwards [Layer.parameter_spec lStar_mem,
    alpha_reference.eventually_const_lt (half_lt_self AStar_pos),hk,
    he.eventually_lt_const (show (0:ℝ) < 1/2 by norm_num),self_mem_nhdsWithin]
    with τ hp ha hw hv hτ x hx
  have hm : (reference τ).Mg ρ ≤ 5/2 := by
    have hh : muStar*(1-τ/(2*AStar)) ≤ muStar := mul_le_of_le_one_right muStar_pos.le
      (sub_le_self _ (div_nonneg (le_of_lt hτ) (mul_pos (by norm_num) AStar_pos).le))
    linarith only [hh,muStar_lt_two,(abs_le.mp hw.2).2,hv]
  have h₀ : AStar/2 ≤ (reference τ).A x :=
    ha.le.trans ((reference τ).lapse_mono (by norm_num : (1:ℝ) ≤ 101/100)
      (by linarith [hx.1] : (1:ℝ) ≤ x) hx.1)
  have h₁ : 1/100000 ≤ (reference τ).f x := by
    rcases le_total x 3 with hz|hz
    · rw [reference,Function.comp_apply,Layer.family_eq lStar_mem hp.1]
      exact rn_floor _ _ hx.1 hz
    exact estimate_floor hx hz hm
  rw [floorValue,div_eq_mul_one_div (_/2)]
  exact mul_le_mul h₀ h₁ (by norm_num) ((half_pos AStar_pos).le.trans h₀)

section Sequences
variable {e : ℕ → Exterior} {t d : ℕ → ℝ}

/-- The fixed-interval hypothesis involves only speeds. It compares
the candidate directly to the reference at equal temperature. -/
def Fixed (e : ℕ → Exterior) (t : ℕ → ℝ) (ρ : ℝ) : Prop :=
  ∃ d : ℕ → ℝ, Tendsto (fun n => d n * scaleLog (t n)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ x ∈ Icc (101/100) ρ, |(e n).g x-(reference (e n).τ).g x| ≤ d n

theorem rate_zero (hl : CoreLimit e t)
    (hd : Tendsto (fun n => d n*scaleLog (t n)) atTop (𝓝 0)) :
    Tendsto d atTop (𝓝 0) := by
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  have hu := hd.abs
  rw [abs_zero] at hu
  apply tendsto_const_nhds.squeeze' hu (Eventually.of_forall fun _ => abs_nonneg _)
  filter_upwards [hl.cold.eventually_lt_const zero_lt_one] with n hn
  have hh : 1 ≤ scaleLog (t n) := le_add_of_nonneg_right
    (log_nonneg ((one_le_div (scale_pos hl.scale n)).mpr hn.le))
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans hh)]
  exact le_mul_of_one_le_right (abs_nonneg _) hh

theorem Fixed.floors (h : Fixed e t ρ) (hl : CoreLimit e t) (hρ : 60 ≤ ρ) :
    ∀ᶠ n in atTop, Floor ρ (floorValue/2) (e n) ∧
      Floor ρ (floorValue/2) (reference (e n).τ) := by
  obtain ⟨d,hd,hh⟩ := h
  filter_upwards [hh,(rate_zero hl hd).eventually_lt_const (half_pos floorValue_pos),
    (cold_scale hl.cold hl.scale).eventually (reference_floor hρ)] with n hn hd' hf
  exact ⟨fun x hx => by linarith only [(abs_le.mp (hn x hx)).1,hf x hx,hd'],
    fun x hx => (half_le_self floorValue_pos.le).trans (hf x hx)⟩

end Sequences

end HawkingRadiation.Density
