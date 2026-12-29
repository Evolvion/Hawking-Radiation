import HawkingRadiation.WaveCertFarError
import HawkingRadiation.WaveCertPanel

/-! # From reduced waves to the physical row at the Laurent join -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

def convertRow (f z : ℝ) (u : Vec) : Vec :=
  ((f:ℂ)*u.1-(z:ℂ)*u.2,(z:ℂ)*u.1)

theorem N_convertRow {f z : ℝ} (hf : |f| ≤ 1) (hz : 0 ≤ z) (u : Vec) :
    N (convertRow f z u) ≤ (1+2*z)*N u := by
  refine (N_le _).trans ?_
  unfold convertRow
  dsimp only
  refine (add_le_add_left (norm_sub_le ..) _).trans ?_
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
    Real.norm_of_nonneg hz]
  linarith only [mul_le_mul hf (N_fst u) (norm_nonneg _) zero_le_one,
    mul_le_mul_of_nonneg_left (N_fst u) hz,mul_le_mul_of_nonneg_left (N_snd u) hz]

theorem convertRow_error {f z : ℝ} (hf : |f| ≤ 1) (hz : 0 ≤ z) (u v : Vec) (y : ℂ) :
    N (y • convertRow f z u - convertRow f z v) ≤ (1+2*z)*N (y • u - v) := by
  rw [show y • convertRow f z u - convertRow f z v = convertRow f z (y • u - v) by
    ext1 <;> simp only [convertRow,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
      smul_eq_mul] <;> ring]
  exact N_convertRow hf hz _

theorem Close.convertRow {f z ε : ℝ} {u v : Vec} (h : Close u v ε) (hf : |f| ≤ 1)
    (hz : 0 ≤ z) :
    Close (convertRow f z u) (convertRow f z v) ((1+2*z)*ε) := by
  obtain ⟨y,hy,he⟩ := h
  exact ⟨y,hy,(convertRow_error hf hz _ _ _).trans
    (mul_le_mul_of_nonneg_left he (by positivity))⟩

theorem convertRow_trial {Z : ℝ} (hZ : 0 < Z) (α γ : ℝ) (m : ℝ → ℂ) :
    convertRow (farF α γ 1) Z (farTrialState Z α γ 1 m) = farRow Z α γ m := by
  have hn := Complex.ofReal_ne_zero.mpr hZ.ne'
  ext1 <;> simp only [convertRow,farTrialState,farRow,one_pow,one_mul]
  push_cast
  field_simp
  ring

variable {g : ℝ → ℝ} {k t R α γ ε : ℝ} {P : Solution g k (Ioi t)}

theorem convertRow_exact (P : Solution g k (Ioi t)) (hk : 0 < k) (R : ℝ) :
    convertRow (g (t*R)) (t*k*R) (reduced P R) = row P R := by
  have hn := Complex.ofReal_ne_zero.mpr hk.ne'
  ext1 <;> simp only [convertRow,reduced,row,Solution.reducedVelocity,Solution.reducedField,
    Wave.Z,Wave.Y,Solution.F,Solution.B,Solution.field,Solution.velocity,
    Complex.mk_eq_add_mul_I] <;> push_cast <;> field_simp
  ring

theorem FarTrial.row_close {m : ℝ → ℂ} (h : FarTrial (t*k*R) α γ m ε)
    (ho : Outgoing P) (hg : Speed g t) (ht : 0 < t) (hk : 0 < k) (hR : 1 < R)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y)
    (ha : |α| ≤ 1) (hc : |γ| ≤ 1) (hz : 32 ≤ t*k*R) :
    Close (row P R) (farRow (t*k*R) α γ m) (5*ε) := by
  have hp (x : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) : |x*farG α γ x/(t*k*R)| ≤ 1/2 := by
    have hz' : 0 < t*k*R := by linarith
    have hx' : |x| ≤ 1 := by rw [abs_of_pos hx.1]; exact hx.2.le
    rw [abs_div,abs_of_pos hz',div_le_iff₀ hz',abs_mul,farG]
    refine (mul_le_of_le_one_left (abs_nonneg _) hx').trans ?_
    refine (abs_add_le ..).trans ?_
    rw [abs_neg,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [mul_le_mul hc hx' (abs_nonneg x) zero_le_one,ha,hz]
  have hb := hf 1 ⟨zero_lt_one,le_rfl⟩
  rw [div_one] at hb
  have hr := radius ht hR
  have h₁ := hg.le hr
  have h₂ := hg.pos hr
  have hm : |farF α γ 1| ≤ 1 := by rwa [← hb,abs_of_pos h₂]
  have hs : 0 < t*k*R := by linarith
  have hd := (h.close ho hg ht hk hR hf hp ⟨zero_lt_one,le_rfl⟩).convertRow hm hs.le
  rw [exactFar_one,convertRow_trial hs,← hb,convertRow_exact P hk] at hd
  refine hd.mono ?_
  have hε := h.nonneg
  field_simp
  linarith only [mul_le_mul_of_nonneg_right hz hε,hε]

end HawkingRadiation.WaveCert
