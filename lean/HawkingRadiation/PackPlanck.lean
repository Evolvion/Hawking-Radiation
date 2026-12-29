import HawkingRadiation.PackPlanckCubic

/-! # Verified polynomial for the Planck weight on a bin

For E approximating exp(−K), F approximating 15K³/p⁴ and a proposed
polynomial W the checker bounds all coefficients of (1−E)W−FE.
The construction of W by formal division is independent of the proof.
-/

open Polynomial Set Real
noncomputable section
namespace HawkingRadiation.Pack.Planck

def code : List ℤ → ℤ
  | [] => 0
  | a::v => a + (base:ℤ)*code v

def fits (v : List ℤ) := v.all (fun a => a.natAbs ≤ limit)

def test (E F : List ℤ) (z : ℤ) : Bool :=
  let r := ((unit:ℤ)-code E)*z-code F*code E
  fits E && fits F && clip bits 128 (2^120) z == z && clip bits 224 (2^132) r == r

def check (f : Bin) (τ : ℚ) (z : ℤ) : Bool :=
  let c := center f τ
  let d := delta f τ
  valid c d && test (decay c d) (factor c d) z

private def dot : List ℤ → List ℤ → ℤ
  | a::u,b::v => a*b + dot u v
  | _,_ => 0

/-- At step j, history contains the first j entries of F+W in reverse order. -/
private def solve (a : ℤ) (E : List ℤ) : ℕ → List ℤ → List ℤ → List ℤ
  | 0,_,_ => []
  | n+1,F,history =>
    let b := F.headD 0
    let d := (a*b+dot E history)/((unit:ℤ)-a)
    d :: solve a E n F.tail ((b+d)::history)

def propose (f : Bin) (τ : ℚ) : ℤ :=
  let c := center f τ
  let d := delta f τ
  let E := decay c d
  code (solve (E.headD 0) E.tail 56 (factor c d) [])

variable {x k : ℝ} {f : Bin} {τ : ℚ} {z : ℤ} {E F : List ℤ}

private theorem rep (hv : fits E) (x : ℝ) :
    ∃ P : Un, Fits P E.length limit ∧ atInt base P = code E ∧
      atReal x P / unit = val x E := by
  induction E with
  | nil => exact ⟨0,Fits.zero _ _,by simp [code],by simp [val]⟩
  | cons a v ih =>
    simp only [fits,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hv
    obtain ⟨q,hq,he,h⟩ := ih hv.2
    have ha : |a| ≤ (limit:ℤ) := by rw [← Int.natCast_natAbs]; exact Int.ofNat_le.mpr hv.1
    refine ⟨X*q+Polynomial.C a,hq.cons ha,?_,?_⟩
    · rw [map_add,map_mul,atInt_C,atInt_X,he,code,add_comm]
    rw [map_add,map_mul,atReal_C,atReal_X,val,← h]
    ring

private theorem residual {P A B : Un}
    (hp : Fits P 128 (2^120)) (ha : Fits A 96 limit) (hb : Fits B 4 limit)
    (hx : |x| ≤ 1) (ht : clip bits 224 (2^132)
      (((unit:ℤ)-atInt base A)*atInt base P-atInt base B*atInt base A) =
      ((unit:ℤ)-atInt base A)*atInt base P-atInt base B*atInt base A) :
    |(1-atReal x A/unit)*(atReal x P/unit) - (atReal x B/unit)*(atReal x A/unit)| ≤
      1/10^25 := by
  have hc : Fits (Polynomial.C (unit:ℤ)) 1 limit := Fits.const (by decide +kernel)
  have hr := ((hc.sub ha).mul hp).sub (hb.mul ha)
  have h := hr.checked (m := 224) bits_pos (b := 2^132) (by decide +kernel) (by decide +kernel)
    (by simpa only [map_sub,map_mul,atInt_C,base] using ht)
  have he := h.estimate hx
  rw [map_sub,map_mul,map_mul,map_sub,atReal_C,Int.cast_natCast] at he
  rw [show (1-atReal x A/unit)*(atReal x P/unit) - (atReal x B/unit)*(atReal x A/unit) =
      (((unit:ℝ)-atReal x A)*atReal x P-atReal x B*atReal x A)/(unit:ℝ)^2 by
      have := unit_pos
      field_simp,abs_div,abs_of_pos (pow_pos unit_pos 2)]
  exact (div_le_div_of_nonneg_right he (sq_nonneg _)).trans (by norm_num [unit])

theorem tested (he : E.length = 96) (hf : F.length = 4) (h : test E F z)
    (hx : |x| ≤ 1) :
    ∃ w, Entry z 128 x w ∧ |w| ≤ 32768 ∧
      |(1-val x E)*w-val x F*val x E| ≤ 1/10^25 := by
  simp only [test,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hp⟩,hr⟩ := h
  obtain ⟨A,hA,eA,vA⟩ := rep ha x
  obtain ⟨B,hB,eB,vB⟩ := rep hb x
  obtain ⟨P,hP,eP⟩ := clip_exists bits_pos (b := 2^120) (by decide +kernel) 128 z
  rw [hp] at eP
  change atInt base P = z at eP
  rw [he] at hA
  rw [hf] at hB
  refine ⟨atReal x P / unit,
    ⟨P,hP.weaken le_rfl (by decide +kernel),eP,rfl⟩,?_,?_⟩
  · rw [abs_div,abs_of_pos unit_pos]
    exact (div_le_div_of_nonneg_right (hP.estimate hx) unit_pos.le).trans (by norm_num [unit])
  rw [← vA,← vB]
  apply residual hP hA hB hx
  rwa [eP,eA,eB]

/-- Every checked thermal polynomial approximates the original physical
weight uniformly over the bin, including the use of the true π. -/
theorem sound (h : check f τ z) (hx : |x| ≤ 1)
    (hk : k = f.freq x * (4*π) / (τ:ℝ)) :
    ∃ w, Entry z 128 x w ∧ |weight k-w| ≤ 1/10^16 := by
  simp only [check,Bool.and_eq_true] at h
  obtain ⟨w,hw,hl,hr⟩ := tested (by simp [decay]) (by simp [factor,powers]) h.2 hx
  exact ⟨w,hw,weight_bound h.1 hx (hk.trans (arg_eq f τ x)) hl hr⟩

end HawkingRadiation.Pack.Planck
