import HawkingRadiation.PackIntegralMean

/-! # Integrating a pointwise verified product over one thermal bin

Uniqueness of packed coefficients makes the pointwise witnesses
consistent throughout the bin. The absolute residual is integrated
against the true Planck weight, plus a constant allowance. -/

open Set MeasureTheory
noncomputable section
namespace HawkingRadiation.Pack

variable {f : Bin} {t x L H ε δ : ℝ} {F : ℝ → ℝ} {A B : ℤ}

def Bin.lowK (f : Bin) (t : ℝ) : ℝ := f.a/(2^64*t)
def Bin.highK (f : Bin) (t : ℝ) : ℝ := f.b/(2^64*t)

theorem Bin.lowK_pos (ht : 0 < t) (ha : 0 < f.a) : 0 < f.lowK t :=
  div_pos (by exact_mod_cast ha) (by positivity)

theorem Bin.lowK_lt (ht : 0 < t) (hab : f.a < f.b) : f.lowK t < f.highK t :=
  div_lt_div_of_pos_right (by exact_mod_cast hab) (by positivity)

theorem Bin.affine (f : Bin) (t x : ℝ) :
    f.freq x/t = (f.highK t-f.lowK t)/2*x + (f.lowK t+f.highK t)/2 := by
  rw [Bin.freq_eq,Bin.lowK,Bin.highK]
  ring

private def coord (L H k : ℝ) : ℝ := k/((H-L)/2) - ((L+H)/2)/((H-L)/2)

private theorem local_coord (h : L < H) (k : ℝ) :
    (H-L)/2 * coord L H k + (L+H)/2 = k := by
  have hh := half_pos (sub_pos.mpr h)
  rw [coord,mul_sub,mul_div_cancel₀ _ hh.ne',mul_div_cancel₀ _ hh.ne',sub_add_cancel]

private theorem coord_bound (h : L < H) {k : ℝ} (hk : k ∈ Ioc L H) :
    |coord L H k| ≤ 1 := by
  have hc := local_coord h k
  have hh := half_pos (sub_pos.mpr h)
  rw [abs_le]
  constructor
  · apply le_of_mul_le_mul_left _ hh
    linarith only [hk.1,hc]
  apply le_of_mul_le_mul_left _ hh
  linarith only [hk.2,hc]

private theorem affine_integral (h : L < H) (G : ℝ → ℝ) :
    (∫ k in Ioc L H, G (coord L H k)) = (H-L)*((∫ x in (-1:ℝ)..1, G x)/2) := by
  have hh := half_pos (sub_pos.mpr h)
  have hl : coord L H L = -1 := by
    apply mul_left_cancel₀ hh.ne'
    linarith only [local_coord h L]
  have hr : coord L H H = 1 := by
    apply mul_left_cancel₀ hh.ne'
    linarith only [local_coord h H]
  unfold coord at hl hr ⊢
  rw [← intervalIntegral.integral_of_le h.le,
    intervalIntegral.integral_comp_div_sub G hh.ne',hl,hr,smul_eq_mul]
  ring

private theorem agreement {p q : Un}
    (hp : Fits p 256 limit) (he : atInt base p = A)
    (hq : Fits q 128 limit) (hf : atInt base q = B)
    {v w : ℝ} (hv : Entry A 256 x v) (hw : Entry B 128 x w) :
    v*w = atReal x (p*q)/(unit:ℝ)^2 := by
  have hl : Entry A 256 x (atReal x p/unit) := ⟨p,hp,he,rfl⟩
  have hr : Entry B 128 x (atReal x q/unit) := ⟨q,hq,hf,rfl⟩
  rw [hv.unique hl,hw.unique hr,map_mul,div_mul_div_comm,sq]

private theorem product_fit {p q : Un} (hp : Fits p 256 limit) (hq : Fits q 128 limit) :
    Fits (p*q) 384 (2^310) :=
  (hp.mul hq).weaken (by decide) (by decide +kernel)

private theorem integrated_gap {G : ℝ → ℝ} (hl : 0 < L) (hh : L < H)
    (hF : IntegrableOn F (Ioc L H)) (hG : IntegrableOn G (Ioc L H))
    (h : ∀ k ∈ Ioc L H, |F k-G k| ≤ ε*weight k+δ) :
    |(∫ k in Ioc L H, F k) - (∫ k in Ioc L H, G k)| ≤
      ε*(∫ k in Ioc L H, weight k)+(H-L)*δ := by
  have hw : IntegrableOn weight (Ioc L H) :=
    weight_integrable.mono_set (fun _ hx => hl.trans hx.1)
  have hd : IntegrableOn (fun _ => δ) (Ioc L H) := by
    exact (continuous_const.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  rw [← integral_sub hF hG,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi := setIntegral_mono_on (hF.sub hG).norm ((hw.const_mul ε).add hd)
    measurableSet_Ioc (fun k hk => by simpa only [Real.norm_eq_abs,Pi.sub_apply,Pi.add_apply] using h k hk)
  refine hi.trans_eq ?_
  simp only [Pi.add_apply]
  rw [integral_add (hw.const_mul ε) hd,integral_const_mul,setIntegral_const,
    Real.volume_real_Ioc_of_le hh.le,smul_eq_mul]

/-- Transfer a normalized frequency enclosure to the true integral.
The encoded factors A and B have at most 256 and 128 coefficients,
respectively. No sign hypothesis on the true integrand is needed. -/
theorem cost (ht : 0 < t) (ha : 0 < f.a) (hab : f.a < f.b)
    (hF : IntegrableOn F (Ioc (f.lowK t) (f.highK t)))
    (h : ∀ x : ℝ, |x| ≤ 1 → ∃ v w : ℝ, Entry A 256 x v ∧ Entry B 128 x w ∧
      |F (f.freq x/t)-v*w| ≤ ε*weight (f.freq x/t)+δ) :
    |(∫ k in Ioc (f.lowK t) (f.highK t), F k) -
      (f.highK t-f.lowK t)*(avg (A*B):ℝ)| ≤
      ε*(∫ k in Ioc (f.lowK t) (f.highK t), weight k)+(f.highK t-f.lowK t)*(δ+1/10^18) := by
  obtain ⟨_,_,⟨p,hp,he,_⟩,⟨q,hq,hf,_⟩,_⟩ := h 0 (by norm_num)
  have hc := product_fit hp hq
  have hd : atInt base (p*q) = A*B := by rw [map_mul,he,hf]
  have hl := Bin.lowK_pos ht ha
  have hh := Bin.lowK_lt ht hab
  let G (x : ℝ) := atReal x (p*q)/(unit:ℝ)^2
  let P (k : ℝ) := G (coord (f.lowK t) (f.highK t) k)
  have hg : Continuous G := hc.continuous.div_const _
  have hg' : Continuous P := hg.comp (show Continuous (coord (f.lowK t) (f.highK t)) by
    unfold coord; fun_prop)
  have hi : IntegrableOn P (Icc (f.lowK t) (f.highK t)) := hg'.integrableOn_Icc
  have hm : ∀ k ∈ Ioc (f.lowK t) (f.highK t), |F k-P k| ≤ ε*weight k+δ := by
    intro k hk
    obtain ⟨v,w,hv,hw,hs⟩ := h _ (coord_bound hh hk)
    rw [agreement hp he hq hf hv hw,Bin.affine,local_coord hh] at hs
    exact hs
  have hb := integrated_gap hl hh hF (hi.mono_set Ioc_subset_Icc_self) hm
  rw [mul_add (f.highK t-f.lowK t),← add_assoc]
  refine (abs_sub_le ..).trans (add_le_add hb ?_)
  unfold P
  rw [affine_integral hh G,← mul_sub,abs_mul,abs_of_pos (sub_pos.mpr hh)]
  exact mul_le_mul_of_nonneg_left (avg_error hc hd) (sub_nonneg.mpr hh.le)

end HawkingRadiation.Pack
