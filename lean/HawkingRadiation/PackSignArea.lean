import HawkingRadiation.PackArea
import HawkingRadiation.PackProjection
import HawkingRadiation.SignWindow

/-! # From a signed matching certificate to a bound on the weighted integral -/
open Polynomial Finset
noncomputable section
namespace HawkingRadiation.Pack

open Set MeasureTheory Real Response.Endpoint

def perResponse : ℝ := 2/10^7
def flatResponse : ℝ := 1000/10^16+1/10^18

def endpointTest (f : Bin) (c t y u : State) (a A B : ℤ) : Bool :=
  let p := product c y
  decide (0 < f.a ∧ f.a < f.b) && inverseCheck p a &&
    projectedCheck p (changeCode c t y u) A && Planck.check f 1 B

theorem scale_eq : scale = (↑(1:ℚ):ℝ)/(4*π) := by
  rw [scale,Response.baseScale_eq ⟨zero_lt_one,le_rfl⟩,Rat.cast_one]

variable {f : Bin} {n : ℕ} {c t y u : State} {a A B : ℤ}

theorem endpointArea (h : Schwarzschild.Shot f n c t y u)
    (hc : endpointTest f c t y u a A B) :
    Area spectral scale perResponse flatResponse f (avg (A*B)) := by
  simp only [endpointTest,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨ha,hb⟩,hi⟩,hr⟩,hp⟩ := hc
  have ht := Response.Endpoint.scale_pos
  have hl := Bin.lowK_pos ht ha
  have hD : IntegrableOn spectral (Ioc (f.lowK scale) (f.highK scale)) :=
    spectral_integrable.mono_set (fun _ hx => hl.trans hx.1)
  apply Area.of_cost ht ha hb hD
  intro x hx
  let k := f.freq x / scale
  have hk : 0 < k := Bin.positive ht ha hb hx
  obtain ⟨w,hw,hw'⟩ := Planck.sound hp hx (Bin.thermal scale_eq f x)
  have hm := h.matched hk hx (mul_div_cancel₀ _ ht.ne')
  obtain ⟨v,hv,hv',hy⟩ := signed_fit h.bounds.2.1 hx hk hm hi hr
  refine ⟨v,w,hv,hw,?_⟩
  change |spectral k - v*w| ≤ perResponse*weight k + 1000/10^16
  rw [show spectral k - v*w = (spectral k-weight k*v) + v*(weight k-w) by ring]
  refine (abs_add_le ..).trans (add_le_add (hy.trans_eq (mul_comm ..)) ?_)
  rw [abs_mul]
  exact (mul_le_mul hv' hw' (abs_nonneg _) (by norm_num)).trans (by norm_num)

end HawkingRadiation.Pack
