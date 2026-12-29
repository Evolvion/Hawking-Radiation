import HawkingRadiation.PrecisionQuantileBoxes

/-! # Certified quantile cuts and first two moments at both endpoints -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Spectrum.Quartile

open HawkingRadiation.Uniform.Warm

def massBox : Box := (64939394022668291490*10^21,64939394022668291492*10^21)
def meanBox : Box := (383222949612893960*10^23,383222949612893968*10^23)
def squareBox : Box := (18799246478265444988*10^22,18799246478265444989*10^22)

lemma mass_ok : Encl massBox mass := by
  have hh := mass_interval
  norm_num [Encl,massBox,val,S] at hh ⊢
  exact hh

lemma mean_ok : Encl meanBox mean := by
  have hh := first_mean
  norm_num [Encl,meanBox,val,S] at hh ⊢
  exact hh

lemma square_ok : Encl squareBox meanSquare := by
  have hh := second_mean
  norm_num [Encl,squareBox,val,S] at hh ⊢
  exact hh

def fluxInv (a : ℕ) :=
  times (minus unit (zBox a)) (recip (times (power (xBox a) 4) (zBox a)))

def U (a : ℕ) :=
  times (minus (momentBox a 1) (times meanBox (momentBox a 0))) (fluxInv a)
def V (a : ℕ) :=
  times (minus (momentBox a 2) (times squareBox (momentBox a 0)))
    (times (fluxInv a) (recip squareBox))

variable {a b : ℕ}

def safe (a : ℕ) := 1 ≤ (times (power (xBox a) 4) (zBox a)).1

instance (a : ℕ) : Decidable (safe a) := by unfold safe; infer_instance

lemma fluxInv_ok (h : safe a) (hx : 0 < cut a) : Encl (fluxInv a) (flux (cut a))⁻¹ := by
  have he := Encl.one.sub (z_ok a) (exp_le_one_iff.mpr (neg_nonpos.mpr hx.le))
  have hi := ((power_ok (x_ok a) 4).mul (z_ok a)).inv h
  have hh := exp_sub_one_pos hx
  have hf : (flux (cut a))⁻¹ =
      (1-exp (-cut a)) * ((cut a)^4*exp (-cut a))⁻¹ := by
    rw [flux,p,exp_neg]
    field_simp
  rw [hf]
  exact he.mul hi

theorem U_ok (h : safe a) (ha : 2 ≤ cut a) : Encl (U a) (R (cut a)) := by
  have hx : 0 < cut a := by linarith
  rw [first_identity hx.le,div_eq_mul_inv]
  exact ((moment_ok ha 1).sub (mean_ok.mul (moment_ok ha 0)) (first_sign hx)).mul (fluxInv_ok h hx)

theorem V_ok (h : safe a) (ha : 2 ≤ cut a) : Encl (V a) (R2 (cut a)) := by
  have hx : 0 < cut a := by linarith
  rw [second_identity hx.le,div_eq_mul_inv,mul_inv]
  exact ((moment_ok ha 2).sub (square_ok.mul (moment_ok ha 0)) (second_sign hx)).mul
    ((fluxInv_ok h hx).mul (square_ok.inv (by decide)))

lemma compare {A B : Box} {x y : ℝ} (ha : Encl A x) (hb : Encl B y)
    (hu : A.2 ≤ B.1) : x ≤ y :=
  ha.2.trans ((div_le_div_of_nonneg_right (Nat.cast_le.mpr hu) S_pos.le).trans hb.1)

theorem locate {j : ℕ} (hj : (j:ℝ)/4 ∈ Ioo (0:ℝ) 1) (ha : 2 ≤ cut a) (hb : 2 ≤ cut b)
    (hl : (ratio massBox (4-j) 4).2 ≤ (momentBox a 0).1)
    (hu : (momentBox b 0).2 ≤ (ratio massBox (4-j) 4).1) :
    quantile ((j:ℝ)/4) hj ∈ Icc (cut a) (cut b) := by
  have hj' : j ≤ 4 := by
    exact_mod_cast (show (j:ℝ) ≤ (4:ℕ) by push_cast; linarith [hj.2])
  have hm := mass_ok.scale (4-j) (by decide : 0 < 4)
  rw [Nat.cast_sub hj',Nat.cast_ofNat,
    show mass*(4-↑j)/4 = (1-↑j/4)*mass by ring] at hm
  exact quantile_test hj (by linarith) (by linarith) (compare hm (moment_ok ha 0) hl)
    (compare (moment_ok hb 0) hm hu)

end HawkingRadiation.Spectrum.Quartile
