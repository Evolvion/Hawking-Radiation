import HawkingRadiation.PackIntegral
import HawkingRadiation.PackTotalIndex

/-! # Exact accumulation of verified frequency bins

The stored rational q measures the integral with respect to ω = t k.
It is divided by t once when recovering the integral in k. The weighted
and constant error allowances add over disjoint bins, so the final
estimate does not grow with the number of bins. -/

open Set MeasureTheory
noncomputable section
namespace HawkingRadiation.Pack

/-- A verified bin with rational mean value a. -/
structure Area (F : ℝ → ℝ) (t ε δ : ℝ) (f : Bin) (a : ℚ) : Prop where
  pos : 0 < f.a
  lt : f.a < f.b
  integrable : IntegrableOn F (Ioc (f.lowK t) (f.highK t))
  error : |(∫ k in Ioc (f.lowK t) (f.highK t), F k) - (f.highK t-f.lowK t)*(a:ℝ)| ≤
    ε*(∫ k in Ioc (f.lowK t) (f.highK t), weight k)+(f.highK t-f.lowK t)*δ

/-- The factor 2^64 converts an integer width to a width in ω. -/
def Bin.mass (f : Bin) (a : ℚ) : ℚ := ((f.b:ℚ)-f.a)/2^64*a

/-- Every mean produced by the packed integrator leads to a multiple
of the same dyadic unit. Exact addition needs no further rounding. -/
theorem Bin.mass_avg (f : Bin) (z : ℤ) :
    f.mass (avg z) = (((f.b-f.a)*Mean.total 0 z 384:ℤ):ℚ)/2^288 := by
  rw [mass,avg,unit,show (288:ℕ) = 64+224 by rfl,pow_add]
  push_cast
  ring

/-- A verified contiguous nonempty interval, with q in frequency units. -/
structure Total (F : ℝ → ℝ) (t ε δ : ℝ) (i j : ℤ) (q : ℚ) : Prop where
  pos : 0 < i
  lt : i < j
  integrable : IntegrableOn F (Ioc ((i:ℝ)/(2^64*t)) ((j:ℝ)/(2^64*t)))
  error : |(∫ k in Ioc ((i:ℝ)/(2^64*t)) ((j:ℝ)/(2^64*t)), F k) - (q:ℝ)/t| ≤
    ε*(∫ k in Ioc ((i:ℝ)/(2^64*t)) ((j:ℝ)/(2^64*t)), weight k) +
      ((j:ℝ)/(2^64*t)-(i:ℝ)/(2^64*t))*δ

variable {F : ℝ → ℝ} {t ε δ : ℝ} {f : Bin} {a b : ℚ} {i j l A B : ℤ}

theorem Area.of_cost (ht : 0 < t) (ha : 0 < f.a) (hab : f.a < f.b)
    (hF : IntegrableOn F (Ioc (f.lowK t) (f.highK t)))
    (h : ∀ x : ℝ, |x| ≤ 1 → ∃ v w : ℝ, Entry A 256 x v ∧ Entry B 128 x w ∧
      |F (f.freq x/t)-v*w| ≤ ε*weight (f.freq x/t)+δ) :
    Area F t ε (δ+1/10^18) f (avg (A*B)) :=
  ⟨ha,hab,hF,cost ht ha hab hF h⟩

theorem Area.total (h : Area F t ε δ f a) : Total F t ε δ f.a f.b (f.mass a) := by
  refine ⟨h.pos,h.lt,h.integrable,?_⟩
  rw [show (f.mass a:ℝ)/t = (f.highK t-f.lowK t)*(a:ℝ) by
    unfold Bin.mass Bin.highK Bin.lowK
    push_cast
    ring]
  exact h.error

theorem Total.add (h : Total F t ε δ i j a) (g : Total F t ε δ j l b) (ht : 0 < t) :
    Total F t ε δ i l (a+b) := by
  let L := (i:ℝ)/(2^64*t)
  let M := (j:ℝ)/(2^64*t)
  let H := (l:ℝ)/(2^64*t)
  have hd : (0:ℝ) < 2^64*t := by positivity
  have hl : 0 < L := div_pos (by exact_mod_cast h.pos) hd
  have hm : 0 < M := div_pos (by exact_mod_cast g.pos) hd
  have h₁ : L < M := div_lt_div_of_pos_right (by exact_mod_cast h.lt) hd
  have h₂ : M < H := div_lt_div_of_pos_right (by exact_mod_cast g.lt) hd
  have hdj : Disjoint (Ioc L M) (Ioc M H) :=
    Ioc_disjoint_Ioc.mpr ((min_le_left _ _).trans (le_max_right _ _))
  have hw : IntegrableOn weight (Ioc L M) :=
    weight_integrable.mono_set (fun _ hx => hl.trans hx.1)
  have hv : IntegrableOn weight (Ioc M H) :=
    weight_integrable.mono_set (fun _ hx => hm.trans hx.1)
  have hu := Ioc_union_Ioc_eq_Ioc h₁.le h₂.le
  refine ⟨h.pos,h.lt.trans g.lt,?_,?_⟩
  · rw [← hu]
    exact h.integrable.union g.integrable
  rw [← hu,setIntegral_union hdj measurableSet_Ioc h.integrable g.integrable,
    setIntegral_union hdj measurableSet_Ioc hw hv,Rat.cast_add,add_div,add_sub_add_comm]
  exact (abs_add_le ..).trans ((add_le_add h.error g.error).trans_eq (by ring))

theorem Total.bound (h : Total F t ε δ i j a) (ht : 0 < t)
    (hh : (j:ℝ)/(2^64*t) ≤ 43) (hε : 0 ≤ ε) (hδ : 0 ≤ δ) :
    |(∫ k in Ioc ((i:ℝ)/(2^64*t)) ((j:ℝ)/(2^64*t)), F k) - (a:ℝ)/t| ≤ ε+43*δ := by
  have hl : 0 < (i:ℝ)/(2^64*t) := div_pos (by exact_mod_cast h.pos) (by positivity)
  have hw : (∫ k in Ioc ((i:ℝ)/(2^64*t)) ((j:ℝ)/(2^64*t)), weight k) ≤ 1 := by
    rw [← weight_unit]
    refine setIntegral_mono_set weight_integrable ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      exact (weight_pos hk).le
    exact Filter.Eventually.of_forall (fun _ hk => hl.trans hk.1)
  exact h.error.trans (add_le_add ((mul_le_mul_of_nonneg_left hw hε).trans_eq (mul_one _))
    (mul_le_mul_of_nonneg_right ((sub_le_self _ hl.le).trans hh) hδ))

end HawkingRadiation.Pack
