import HawkingRadiation.SignOut
import HawkingRadiation.SignUniform
import HawkingRadiation.WaveCertRow

/-! # Residual in the outgoing row variation at infinity -/

open Filter Set MeasureTheory
open scoped Topology ComplexConjugate
noncomputable section
namespace HawkingRadiation.Response.Endpoint

open WaveCert

namespace FarEnd

variable {Z α γ a b v : ℝ} {m u : ℝ → ℂ}

def base (Z α γ : ℝ) (m : ℝ → ℂ) (v : ℝ) : Vec :=
  ((farF α γ v:ℂ)*(m v + v*deriv m v) - Complex.I*(Z/v:ℝ)*m v,
    (Z/v:ℝ)*m v)

def change (Z α γ a b : ℝ) (m u : ℝ → ℂ) (v : ℝ) : Vec :=
  ((farF α γ v:ℂ)*(u v + v*deriv u v) + (farChange a b v:ℂ)*(m v + v*deriv m v) -
    Complex.I*(Z/v:ℝ)*u v, (Z/v:ℝ)*u v)

def err (Z α γ a b : ℝ) (m u : ℝ → ℂ) (v : ℝ) : Vec :=
  (-(farRes Z α γ v u - farL (farChange a b v) (farG a b v) v m) / v,0)

def freq (Z α γ v : ℝ) := -Z/(v^2*farF α γ v)
def source (Z α γ a b v : ℝ) := Z*farChange a b v/(v^2*farF α γ v^2)

theorem base_one (Z α γ : ℝ) (m : ℝ → ℂ) : base Z α γ m 1 = farRow Z α γ m := by
  simp [base,farRow]

theorem change_one (Z α γ a b : ℝ) (m u : ℝ → ℂ) :
    change Z α γ a b m u 1 = farRowChange Z α γ a b m u := by
  simp [change,farRowChange]

theorem convert_base (hv : 0 < v) (hz : 0 < Z) (α γ : ℝ) (m : ℝ → ℂ) :
    convertRow (farF α γ v) (Z/v) (farTrialState Z α γ v m) = base Z α γ m v := by
  have hn := Complex.ofReal_ne_zero.mpr hz.ne'
  have hn' := Complex.ofReal_ne_zero.mpr hv.ne'
  ext1 <;> simp only [convertRow,farTrialState,base]
  push_cast
  field_simp
  ring

theorem err_bound {ε : ℝ} (h : FarTangent Z α γ a b m u ε) (hv : v ∈ Ioo (0:ℝ) 1) :
    N (err Z α γ a b m u v) ≤ ε/v := by
  refine (N_le _).trans ?_
  simp only [err,norm_zero,add_zero,norm_div,norm_neg,Complex.norm_real,Real.norm_of_nonneg hv.1.le]
  exact div_le_div_of_nonneg_right (h.residual v hv) hv.1.le

theorem change_deriv (a b v : ℝ) : HasDerivAt (farChange a b) (farG a b v) v := by
  refine (((hasDerivAt_id' v).const_mul (-a)).fun_add (((hasDerivAt_id' v).fun_pow 2).const_mul b)).congr_deriv ?_
  unfold farG
  norm_num
  ring

private theorem amp_deriv (hm : Differentiable ℝ m) (hm' : Differentiable ℝ (deriv m))
    (v : ℝ) : HasDerivAt (fun x : ℝ => m x+x*deriv m x)
      (2*deriv m v+v*deriv (deriv m) v) v := by
  refine ((hm v).hasDerivAt.fun_add ((hasDerivAt_id' v).ofReal_comp.fun_mul
    (hm' v).hasDerivAt)).congr_deriv ?_
  push_cast
  ring

private theorem z_deriv (Z : ℝ) (hv : 0 < v) :
    HasDerivAt (fun x => Z/x) (-Z/v^2) v := by
  refine ((hasDerivAt_const _ Z).div (hasDerivAt_id' v) hv.ne').congr_deriv ?_
  ring

/-- Differentiating the Laurent ansatz produces the shifted source
σ(J-iI)C. The singular part is thus a pure phase, not a row error. -/
theorem phased_deriv {p : ℝ → ℂ} (hm : Differentiable ℝ m)
    (hm' : Differentiable ℝ (deriv m)) (hu : Differentiable ℝ u)
    (hu' : Differentiable ℝ (deriv u)) (hv : 0 < v) (hf : 0 < farF α γ v)
    (hp : HasDerivAt p (Complex.I*(freq Z α γ v:ℂ)*p v) v) (a b : ℝ) :
    HasDerivAt (fun x => p x • change Z α γ a b m u x)
      (freq Z α γ v • J (p v • change Z α γ a b m u v) +
        (-2/v) • D (p v • change Z α γ a b m u v) +
        outSource (source Z α γ a b v) (source Z α γ a b v) (p v • base Z α γ m v) +
        p v • err Z α γ a b m u v) v := by
  have h₁ := Complex.ofReal_ne_zero.mpr hv.ne'
  have h₂ := Complex.ofReal_ne_zero.mpr hf.ne'
  have hA := (farF_deriv α γ v).ofReal_comp.fun_mul (amp_deriv hu hu' v)
  have hB := (change_deriv a b v).ofReal_comp.fun_mul (amp_deriv hm hm' v)
  have hZ := (z_deriv Z hv).ofReal_comp
  have hC := (hZ.const_mul Complex.I).fun_mul (hu v).hasDerivAt
  have hD := hZ.fun_mul (hu v).hasDerivAt
  refine (hp.smul (((hA.fun_add hB).fun_sub hC).prodMk hD)).congr_deriv ?_
  ext1 <;> simp only [base,change,err,freq,source,farRes,farL,outSource,J,D,
    Prod.fst_sub,Prod.snd_sub,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
    Complex.real_smul,smul_eq_mul] <;> push_cast <;> field_simp <;> ring_nf
  simp only [Complex.I_sq]
  ring

end FarEnd

end HawkingRadiation.Response.Endpoint
