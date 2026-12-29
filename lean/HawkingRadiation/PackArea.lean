import HawkingRadiation.PackPartition
import HawkingRadiation.PackPlanck
import HawkingRadiation.PackInverse
import HawkingRadiation.WaveCertEvaluate

/-! # From an ordinary matching certificate to a bound on the weighted integral -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set MeasureTheory Real WaveCert HawkingRadiation.Uniform

def density (e : Exterior) (k : ℝ) := exteriorSpectrum e k * weight k

def perPower : ℝ := 5/10^10
def flatPower : ℝ := 8/10^16+1/10^18

def ordinaryTest (s : Site) (f : Bin) (n : ℕ) (c u : State) (A B : ℤ) : Bool :=
  decide (0 < f.a ∧ f.a < f.b ∧ n ≤ 128) && inverseCheck (product c u) A &&
    Planck.check f s.charges.τ B

variable {f : Bin} {t x : ℝ}

theorem Bin.positive (ht : 0 < t) (ha : 0 < f.a) (hb : f.a < f.b)
    (hx : |x| ≤ 1) : 0 < f.freq x/t := by
  rw [Bin.affine]
  have hl := Bin.lowK_pos ht ha
  have hh := Bin.lowK_lt ht hb
  linarith only [hl,mul_le_mul_of_nonneg_left (abs_le.mp hx).1 (sub_nonneg.mpr hh.le)]

theorem Bin.thermal {τ : ℚ} (ht : t = (τ:ℝ)/(4*π)) (f : Bin) (x : ℝ) :
    f.freq x/t = f.freq x*(4*π)/(τ:ℝ) := by
  rw [ht,div_div_eq_mul_div]

variable {e : Exterior} {s : Site} {n : ℕ} {c u : State} {A B : ℤ}

theorem ordinaryArea (hs : s.Valid e) (h : Shot s f n c u)
    (hc : ordinaryTest s f n c u A B) :
    Area (density e) (horizonScale e) perPower flatPower f (avg (A*B)) := by
  obtain ⟨r,rfl,rfl,hr,hq⟩ := h
  simp only [ordinaryTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ha,hb,hn⟩,hi⟩,hp⟩ := hc
  have ht := horizonScale_pos e
  have hl := Bin.lowK_pos ht ha
  have hD : IntegrableOn (density e) (Ioc (r.f.lowK (horizonScale e)) (r.f.highK (horizonScale e))) :=
    (exteriorSpectrum_integrable e).mono_set (fun _ hx => hl.trans hx.1)
  apply Area.of_cost ht ha hb hD
  intro x hx
  let k := r.f.freq x / horizonScale e
  have hk : 0 < k := Bin.positive ht ha hb hx
  have he : horizonScale e = (s.charges.τ:ℝ)/(4*π) := by rw [hs.temperature,horizonScale]
  obtain ⟨w,hw,hw'⟩ := Planck.sound hp hx (Bin.thermal he r.f x)
  obtain ⟨C,U,M,hC,hU,_,hm,hM⟩ := WaveCert.evaluate hs
    (show horizonScale e * k = r.f.freq x from mul_div_cancel₀ _ ht.ne') hk hx hr hq
  obtain ⟨v,hv,hv',hy⟩ := power_fit hn hC hU hx hM hi
  refine ⟨v,w,hv,hw,?_⟩
  change |density e k - v*w| ≤ perPower*weight k + 8/10^16
  rw [density,hm,show 1/M^2 * weight k - v*w =
    (1/M^2-v)*weight k + v*(weight k-w) by ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_pos (weight_pos hk)]
  exact add_le_add (mul_le_mul_of_nonneg_right hy (weight_pos hk).le)
    ((mul_le_mul hv' hw' (abs_nonneg _) (by norm_num)).trans (by norm_num))

end HawkingRadiation.Pack
