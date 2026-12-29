import HawkingRadiation.DensityCubic

/-! # A finite integrated comparison without a change of order -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Density

structure Kernel (F : ℝ → ℝ) (L : ℝ) : Prop where
  positive : 0 < L
  measurable : Measurable F
  bound : ∀ s, F s ∈ Icc 0 (L*weight s)

def term (F h : ℝ → ℝ) (s : ℝ) := 2*F s*cubic (tail h s)*h s
def power (s₀ : ℝ) (F h : ℝ → ℝ) := ∫ s in Ioi s₀, term F h s
def moment (s₀ : ℝ) (h : ℝ → ℝ) := ∫ s in Ioi s₀, weight s*tail h s*h s

variable {F h g : ℝ → ℝ} {s₀ ρ L χ : ℝ}

theorem Profile.moment_integrable (p : Profile s₀ ρ h) :
    IntegrableOn (fun s => weight s*tail h s*h s) (Ioi s₀) := by
  refine Integrable.mono' (p.integrable.const_mul ρ)
    ((weight_cont.aestronglyMeasurable.mul p.measurable).mul
      p.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have ht := p.range (le_of_lt hs)
  have he := p.nonneg s hs
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (weight_nonneg _) ht.1) he)]
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left ht.1 (weight_le s)).trans ht.2) he

theorem Profile.moment_nonneg (p : Profile s₀ ρ h) : 0 ≤ moment s₀ h :=
  setIntegral_nonneg measurableSet_Ioi fun _ hs => mul_nonneg
    (mul_nonneg (weight_nonneg _) (p.range (le_of_lt hs)).1) (p.nonneg _ hs)

theorem Profile.term_integrable (p : Profile s₀ ρ h) (f : Kernel F L) :
    IntegrableOn (term F h) (Ioi s₀) := by
  have hm : AEStronglyMeasurable (fun s => cubic (tail h s)) (volume.restrict (Ioi s₀)) :=
    ((aestronglyMeasurable_const (b := (1:ℝ))).add p.measurable).pow 3
  refine Integrable.mono' (p.integrable.const_mul (2*L*cubic ρ))
    (((f.measurable.aestronglyMeasurable.const_mul 2).mul hm).mul
      p.integrable.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have ht := p.range (le_of_lt hs)
  have he := p.nonneg s hs
  have hu := f.bound s
  have hv := hu.2.trans (mul_le_of_le_one_right f.positive.le (weight_le s))
  unfold term
  rw [norm_eq_abs,abs_of_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) hu.1) (cubic_nonneg ht.1)) he)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num)) (cubic_le ht)
      (cubic_nonneg ht.1) (mul_nonneg (by norm_num) f.positive.le)) he

def factor (L ρ : ℝ) := 2*L*cubic ρ + 4*L*lip ρ*ρ
def second (L ρ : ℝ) := 4*L*lip ρ

theorem factor_pos (hL : 0 < L) (hρ : 0 ≤ ρ) : 0 < factor L ρ := by
  unfold factor cubic lip
  positivity

theorem integrated (p : Profile s₀ ρ h) (q : Profile s₀ ρ g) (f : Kernel F L)
    (hs : 0 ≤ s₀) (hχ : χ ∈ Icc (0:ℝ) 2) :
    χ * power s₀ F g - power s₀ F h ≤ factor L ρ * deficit s₀ χ h g +
      second L ρ * (|χ-1| * moment s₀ g) := by
  let d := deficit s₀ χ h g
  let a := fun s => weight s * error χ h g s
  let b := fun s => weight s * tail g s * g s
  have ha : IntegrableOn a (Ioi s₀) := deficit_integrable p q χ
  have hb : IntegrableOn b (Ioi s₀) := q.moment_integrable
  have hc := ha.const_mul (2*L*cubic ρ)
  have hd := q.integrable.const_mul d
  have he := hb.const_mul |χ-1|
  have hj := (hd.add he).const_mul (4*L*lip ρ)
  simp only [Pi.add_apply] at hj
  have hu := (q.term_integrable f).const_mul χ
  have hv := p.term_integrable f
  have hw : (∫ s in Ioi s₀, χ*term F g s - term F h s) ≤
      ∫ s in Ioi s₀, 2*L*cubic ρ*a s + 4*L*lip ρ*(d*g s + |χ-1| * b s) := by
    refine setIntegral_mono_on (hu.sub hv) (hc.add hj) measurableSet_Ioi ?_
    intro s h'
    exact pointwise (p.range (le_of_lt h')) (q.range (le_of_lt h')) (weight_nonneg _)
      (deficit_nonneg _ _ _ _) (tail_deficit p q hs (le_of_lt h') χ)
      hχ (q.nonneg _ h') f.positive.le (f.bound _)
  rw [integral_sub hu hv,integral_const_mul,integral_add hc hj,
    integral_const_mul,integral_const_mul,integral_add hd he,
    integral_const_mul,integral_const_mul] at hw
  change χ*power s₀ F g - power s₀ F h ≤ 2*L*cubic ρ*d +
    4*L*lip ρ*(d*tail g s₀ + |χ-1| * moment s₀ g) at hw
  have hl := f.positive
  have hd' : 0 ≤ d := deficit_nonneg _ _ _ _
  have hx := mul_le_mul_of_nonneg_left q.bounded
    (show 0 ≤ 4*L*lip ρ*d by have := lip_nonneg ρ; positivity)
  unfold factor second
  change _ ≤ _ * d + _
  linarith only [hw,hx]

end HawkingRadiation.Density
