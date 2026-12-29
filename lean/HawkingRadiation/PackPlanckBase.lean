import HawkingRadiation.PackCharged
import HawkingRadiation.RetainedLoss
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The thermal factor on a dyadic frequency bin

Use a rational approximation p to π and write the resulting argument
as K = c + d x. The physical argument is k = (π/p) K. Treating this
as one rescaling avoids loss of precision near zero. -/

open Real Set
noncomputable section
namespace HawkingRadiation.Pack.Planck

def p : ℚ := 314159265358979323846/10^20
def scale : ℝ := π / (p:ℝ)

def center (f : Bin) (τ : ℚ) : ℚ := f.center*(4*p)/τ
def delta (f : Bin) (τ : ℚ) : ℚ := f.delta*(4*p)/τ

def valid (c d : ℚ) : Bool :=
  decide (1/2000000 ≤ c-|d|) && decide (c ≤ 64) && decide (|d| ≤ 12)

def arg (c d : ℚ) (x : ℝ) : ℝ := c + x*d

def cubic (K : ℝ) : ℝ := 15*K^3/(p:ℝ)^4
def proxy (K : ℝ) : ℝ := cubic K / (exp K-1)

variable {c d : ℚ} {x K k : ℝ}

theorem p_ge : 3 ≤ (p:ℝ) := by norm_num [p]
theorem p_pos : 0 < (p:ℝ) := lt_of_lt_of_le (by norm_num) p_ge

theorem scale_bounds : scale ∈ Icc (1:ℝ) (1+1/10^20) := by
  rw [scale,mem_Icc,le_div_iff₀ p_pos,div_le_iff₀ p_pos]
  norm_num [p]
  constructor
  · linarith only [pi_gt_d20]
  linarith only [pi_lt_d20]

theorem arg_eq (f : Bin) (τ : ℚ) (x : ℝ) :
    f.freq x * (4*π) / (τ:ℝ) = arg (center f τ) (delta f τ) x * scale := by
  have hp := p_pos
  simp only [Bin.freq,center,delta,arg,scale]
  push_cast
  field_simp

theorem valid_spec (h : valid c d) :
    0 ≤ (c:ℝ) ∧ (c:ℝ) ≤ 64 ∧ |(d:ℝ)| ≤ 12 ∧ 1/2000000 ≤ (c:ℝ)-|(d:ℝ)| := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hl,hu⟩,hd⟩ := h
  have hw : ((1/2000000 : ℚ):ℝ) ≤ ((c-|d|:ℚ):ℝ) := by exact_mod_cast hl
  push_cast at hw
  exact ⟨by exact_mod_cast (show (0:ℚ) ≤ c by linarith only [hl,abs_nonneg d]),
    by exact_mod_cast hu,by exact_mod_cast hd,hw⟩

theorem arg_range (h : valid c d) (hx : |x| ≤ 1) :
    arg c d x ∈ Icc (1/2000000:ℝ) 80 := by
  obtain ⟨_,hc,hd,hl⟩ := valid_spec h
  have hxd : |x*(d:ℝ)| ≤ |(d:ℝ)| := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hx (abs_nonneg _)).trans_eq (one_mul _)
  unfold arg
  exact ⟨by linarith only [hl,(abs_le.mp hxd).1],by linarith only [hc,hd,(abs_le.mp hxd).2]⟩

theorem cubic_range (h : K ∈ Icc (1/2000000:ℝ) 80) :
    cubic K ∈ Icc (0:ℝ) (10^6) := by
  have hp := p_pos
  have hk := (by norm_num : (0:ℝ) < 1/2000000).trans_le h.1
  unfold cubic
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  linarith only [pow_le_pow_left₀ hk.le h.2 3,pow_le_pow_left₀ (by norm_num) p_ge 4]

theorem proxy_range (h : K ∈ Icc (1/2000000:ℝ) 80) :
    proxy K ∈ Icc (0:ℝ) 2 := by
  have hk := (by norm_num : (0:ℝ) < 1/2000000).trans_le h.1
  have he : 0 < exp K - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hk)
  refine ⟨div_nonneg (cubic_range h).1 he.le,(div_le_iff₀ he).mpr ?_⟩
  have hu := sum_le_exp_of_nonneg hk.le 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at hu
  rw [cubic,div_le_iff₀ (pow_pos p_pos 4)]
  have hw := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) p_ge 4)
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he.le)
  linarith only [hu,hw,hk,sq_nonneg K,he]

private theorem ratio_bound (h : K ∈ Icc (1/2000000:ℝ) 80) (he : k = K*scale) :
    |1-(exp K-1)/(scale*(exp k-1))| ≤ 1/10^17 := by
  have hK := (by norm_num : (0:ℝ) < 1/2000000).trans_le h.1
  have hs := scale_bounds
  have hk : K ≤ k := by rw [he]; exact le_mul_of_one_le_right hK.le hs.1
  have hkp := hK.trans_le hk
  have hs' := zero_lt_one.trans_le hs.1
  have hk' : k ≤ 160 := by
    rw [he]
    exact (mul_le_mul h.2 (hs.2.trans (by norm_num : (1:ℝ)+1/10^20 ≤ 2))
      hs'.le (by norm_num)).trans (by norm_num)
  have he' : 0 < exp k-1 := sub_pos.mpr (one_lt_exp_iff.mpr hkp)
  have hd : 0 ≤ exp k-1-(exp K-1) := sub_nonneg.mpr (sub_le_sub_right
    (exp_le_exp.mpr hk) _)
  have hl := le_mul_of_one_le_left he'.le hs.1
  have hr : exp k-exp K ≤ exp k*(k-K) := by
    have hu := mul_le_mul_of_nonneg_left (add_one_le_exp (K-k)) (exp_pos k).le
    rw [← exp_add,add_sub_cancel] at hu
    linarith only [hu]
  have hδ : k-K ≤ 1/10^20*k := by
    linarith only [he,mul_le_mul_of_nonneg_left hs.2 hK.le,hk]
  have hb : k*exp k ≤ 161*(exp k-1) := by
    linarith only [mul_le_mul_of_nonneg_right hk' he'.le,add_one_le_exp k]
  have ht : scale*(exp k-1) - (exp K-1) ≤ 1/10^17*(scale*(exp k-1)) := by
    linarith only [hr,mul_le_mul_of_nonneg_left hδ (exp_pos k).le,hb,
      mul_le_mul_of_nonneg_right hs.2 he'.le,hl,he']
  have hp := mul_pos hs' he'
  rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hp).mpr (by linarith only [hd,hl]))),
    sub_div' hp.ne',one_mul,div_le_iff₀ hp]
  exact ht

theorem proxy_error (h : K ∈ Icc (1/2000000:ℝ) 80) (he : k = K*scale) :
    |weight k-proxy K| ≤ 2/10^17 := by
  have hK := (by norm_num : (0:ℝ) < 1/2000000).trans_le h.1
  have hp := p_pos
  have hs := zero_lt_one.trans_le scale_bounds.1
  have h₁ := sub_pos.mpr (one_lt_exp_iff.mpr hK)
  have h₂ := sub_pos.mpr (one_lt_exp_iff.mpr (show 0 < k by rw [he]; exact mul_pos hK hs))
  have hg : π = scale*(p:ℝ) := (div_mul_cancel₀ _ hp.ne').symm
  have hw : weight k = proxy K*((exp K-1)/(scale*(exp k-1))) := by
    rw [weight,Spectrum.p,proxy,cubic,hg]
    field_simp
    rw [he]
    ring
  rw [abs_sub_comm,hw]
  have hh := proxy_range h
  rw [show proxy K - proxy K * ((exp K - 1) / (scale * (exp k - 1))) =
      proxy K * (1-(exp K-1)/(scale*(exp k-1))) by ring,abs_mul,abs_of_nonneg hh.1]
  exact (mul_le_mul hh.2 (ratio_bound h he) (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem bose_lower (h : K ∈ Icc (1/2000000:ℝ) 80) :
    1/4000000 ≤ 1-exp (-K) := by
  rw [exp_neg]
  have hp := exp_pos K
  rw [le_sub_comm,inv_le_iff_one_le_mul₀ hp]
  linarith only [add_one_le_exp K,h.1]

end HawkingRadiation.Pack.Planck
