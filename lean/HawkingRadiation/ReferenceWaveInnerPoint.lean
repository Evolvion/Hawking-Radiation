import HawkingRadiation.ReferenceWaveInnerIntegral
import HawkingRadiation.ReferenceWaveOuterWall

/-! # The physical replacement cost through logarithmic order

Uniform error bounds in both the low and high frequency regions
yield one integrable bound independent of the family parameter.
-/
open Set Filter MeasureTheory Real
open scoped Topology
noncomputable section

namespace HawkingRadiation.ReferenceWave.Inner
open Transfer Throat

variable {e : Exterior} {k t α δ μ N D : ℝ}

def denomC (α k : ℝ) :=
  integratedC α k + (69120*(middleC α)^2+144^2+denomError)*k^2

def firstC (α k : ℝ) := lossBound α k + 2*C*k + C*k^2

def smallC (α k : ℝ) :=
  denomC α k + (frequencyBound α k+24*Outer.first k)*firstC α k

def largeC (α k : ℝ) :=
  41474*(144*k)^2 + (2*π*k/α)*(144*k) + c₀ α k*(144*k)

theorem tame : ∀ α, Tame (fun k => smallC α k + largeC α k) := by
  intro α
  have K := Tame.var
  have H := K.pow 2
  have Z := Tame.const
  have hc₀ : Tame (c₀ α) := ((Z _).mul H).mul (Z _)
  have hc₂ : Tame (c₂ α) := by
    refine (Z _).mul ((Z _).mul (Tame.add (Tame.add ?_ ?_) ?_))
    · exact (Z _).mul (((Z _).mul K).pow 2)
    · exact ((Z _).mul (((Z _).mul H).add (K.mul (Z _)))).mul (((Z _).mul K).add K)
    · exact (K.mul (Z _)).mul (((Z _).mul H).add (K.mul (Z _)))
  have hc₁ : Tame (c₁ α) := by
    have hs : Tame (fun k => slow (1/α) (14/α) (coreC α*k) (phaseC α*k^2) k) :=
      ((((Z _).mul H).mul (((Z _).mul K).add K)).add ((((Z _).mul H).mul (Z _)).mul (Z _)) |>.add
        (((Z _).mul H).mul (((Z _).mul K).add K))).add ((((Z _).mul K).mul (Z _)).mul H)
    exact (Z _).mul (((Z _).mul hs).add (((Z _).mul H).mul (Z _)))
  have hf : Tame (farC α) :=
    (Z _).mul ((Z _).add ((Z _).mul (((Z _).mul H).add (K.mul (Z _)))))
  have hi : Tame (integratedC α) := (((((Z _).mul hc₂).add hc₁).add hf).add
    (((Z _).mul H).mul (Z _))).add (hc₀.mul (Z _))
  have hd : Tame (denomC α) := hi.add ((Z _).mul H)
  have hl : Tame (fun k => lossBound α k) := ((Z _).mul (((Z _).mul K).pow 2)).add
    (((Z _).mul ((((Z _).mul K).add (Z _)).pow 2)).div α)
  have ha : Tame (firstC α) := (hl.add ((Z _).mul K)).add ((Z _).mul H)
  have hm : Tame (frequencyBound α) := ((Z _).mul ha).add ((Z _).mul K)
  have ho : Tame Outer.first := H.add ((((Z _).mul H).add (Z _)).mul (Z _))
  have hu : Tame (smallC α) := hd.add ((hm.add ((Z _).mul ho)).mul ha)
  have hv : Tame (largeC α) := (((Z _).mul (((Z _).mul K).pow 2)).add
    ((((Z _).mul K).div α).mul ((Z _).mul K))).add (hc₀.mul ((Z _).mul K))
  exact hu.add hv

theorem denom (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
    (hc : k*t ≤ 1/144) (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2) :
    |1-w.d - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      denomC α k * t^2 := by
  have ht := h.time
  have hu := mul_le_mul_of_nonneg_right (integrated w h hk hc ht') ht.le
  conv_lhs at hu => rhs; rw [← abs_of_pos ht]
  rw [← abs_mul,(w.identity h).2,sub_mul,sub_mul,div_mul_cancel₀ _ ht.ne'] at hu
  have hv := w.edge_loss h hk hc
  have hz := w.static_denom h hk hc hN
  rw [denomC,abs_le]
  constructor <;> linarith only [(abs_le.mp hu).1,(abs_le.mp hu).2,
    (abs_le.mp hv).1,(abs_le.mp hv).2,(abs_le.mp hz).1,(abs_le.mp hz).2]

theorem small (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
    (hc : k*t ≤ 1/144) (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2)
    (hs : WallSolution (t*μ) (t*12) k N) (ht'' : t*12 ≤ 1) :
    |D-N - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      smallC α k * t^2 := by
  have ht := h.time
  have ht₀ := ht'.trans h.unit
  have hn := hN.1
  have hc' : k*t ≤ 1/24 := by linarith
  have hg : Outer.Cut hs.w (t*12) := ⟨hk,mul_nonneg ht.le h.mass.1,h.outside,h.gap,
    hs.reflecting⟩
  have he := hg.linear hs.outgoing ht''
  rw [hs.density] at he
  have h₀ : |N-1| ≤ 24*Outer.first k*t := by
    have hu := mul_le_mul hN.2 he (abs_nonneg _) (by norm_num)
    rw [show N-1 = -(N*(N⁻¹-1)) by field_simp; ring,abs_neg,abs_mul,abs_of_pos hn]
    exact hu.trans_eq (by ring)
  have h₁ : |D-1| ≤ (frequencyBound α k+24*Outer.first k)*t := by
    have hu := cost_bound w h hk hN ht₀
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at hu
    exact (abs_sub_le D N 1).trans ((add_le_add hu h₀).trans_eq (by ring))
  have h₂ : |1-w.d| ≤ firstC α k*t := by
    have hu := w.error h hk hN hc'
    have hv := loss_bound h w.incoming hk ht₀
    change |(1-w.L)/t| ≤ _ at hv
    rw [abs_div,abs_of_pos ht,div_le_iff₀ ht] at hu hv
    have hh := Real.sqrt_le_one.mpr (sub_le_self (1:ℝ) (Complex.normSq_nonneg w.z))
    change √(1-w.L) ≤ 1 at hh
    have hp := C_pos
    rw [abs_sub_comm] at hu
    refine (abs_sub_le 1 w.L w.d).trans ?_
    unfold firstC
    linarith only [hu,hv,mul_le_of_le_one_left (show 0 ≤ 2*C*k*t by positivity) hh,
      mul_le_of_le_one_right (show 0 ≤ C*k^2*t by positivity) ht₀]
  have h₃ : |(D-N)-(1-w.d)| ≤ (frequencyBound α k+24*Outer.first k)*firstC α k*t^2 := by
    have hh := w.difference h hk hN
    rw [← mul_div_assoc] at hh
    rw [div_left_inj' ht.ne'] at hh
    rw [hh,show D*(1-w.d)-(1-w.d) = (D-1)*(1-w.d) by ring,abs_mul]
    exact (mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)).trans_eq (by ring)
  have h₄ := denom w h hk hc ht' hN
  rw [smallC,abs_le]
  constructor <;> linarith only [(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    (abs_le.mp h₄).1,(abs_le.mp h₄).2]

theorem large (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
    (hc : 1/144 ≤ k*t) (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2) :
    |D-N - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      largeC α k * t^2 := by
  have ht := h.time
  have ha := h.positive
  have hn := w.power h hk hN
  have h₀ : |D-N| ≤ 41474*(144*k)^2*t^2 := by
    have hu := pow_le_pow_left₀ zero_le_one (by linarith : 1 ≤ 144*k*t) 2
    rw [abs_le]
    constructor <;> linarith only [hu,hN.1,hN.2,hn.1,hn.2]
  have h₁ : |t*(loss k/e.A 1)| ≤ (2*π*k/α)*(144*k)*t^2 := by
    have hh : 0 < loss k := by rw [loss_eq hk]; have := Spectrum.b_pos hk; positivity
    have hu : loss k ≤ 2*π*k := by
      rw [loss_eq hk]
      linarith only [mul_lt_mul_of_pos_left (Spectrum.b_lt_half hk) pi_pos]
    have hx := ha.trans_le h.floor
    rw [abs_of_pos (by positivity)]
    refine (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hu ha h.floor) ht.le).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hc (show 0 ≤ (2*π*k/α)*t by positivity)]
  have h₂ : |drift (e.A 1) (shift e t δ) k*t^2*log (1/t)| ≤ c₀ α k*(144*k)*t^2 := by
    have hu : |log (1/t)| ≤ 144*k := by
      have hh := (one_le_div ht).mpr (ht'.trans h.unit)
      rw [abs_of_nonneg (log_nonneg hh)]
      exact (log_le_sub_one_of_pos (by positivity)).trans
        ((sub_le_self _ zero_le_one).trans ((div_le_iff₀ ht).mpr (by linarith)))
    have hp := drift_bound ha h.floor h.shift_bound k
    rw [abs_mul,abs_mul,abs_of_pos (sq_pos_of_pos ht)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hp (sq_nonneg _)) hu (abs_nonneg _)
      (by unfold c₀; positivity)).trans_eq (by ring)
  refine (abs_sub ..).trans ((add_le_add ((abs_sub ..).trans (add_le_add h₀ h₁)) h₂).trans_eq ?_)
  unfold largeC
  ring

theorem pointwise (w : AtCut e t k D N) (h : Profile e t α δ μ) (hk : 0 < k)
    (ht' : t ≤ α) (hN : N ∈ Ioc (0:ℝ) 2)
    (hs : WallSolution (t*μ) (t*12) k N) (ht'' : t*12 ≤ 1) :
    |D-N - t*(loss k/e.A 1) - drift (e.A 1) (shift e t δ) k * t^2 * log (1/t)| ≤
      (smallC α k + largeC α k)*t^2 := by
  have ha := h.positive
  rcases le_total (k*t) (1/144) with hc|hc
  · have hp : 0 ≤ largeC α k := by unfold largeC c₀; positivity
    exact (small w h hk hc ht' hN hs ht'').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hp) (sq_nonneg _))
  · have hp : 0 ≤ smallC α k := by
      have hh := C_pos
      unfold smallC denomC integratedC c₂ c₁ c₀ farC slow fast denomError diskBound
        frequencyBound firstC lossBound majorant Outer.first linear edge phaseC coreC middleC
      positivity
    exact (large w h hk hc ht' hN).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hp) (sq_nonneg _))

end HawkingRadiation.ReferenceWave.Inner
