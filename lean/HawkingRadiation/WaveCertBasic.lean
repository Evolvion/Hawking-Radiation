import HawkingRadiation.TransitionRow

/-! # Physical-radius variables for certifying the spherical waves

The product type has a maximum norm by default. The energy estimates
below use the Euclidean norm instead. The Wronskian uses a bilinear
pairing, without conjugation. -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

abbrev Vec := ℂ × ℂ

def N (u : Vec) : ℝ := √(‖u.1‖^2 + ‖u.2‖^2)

def dot (u v : Vec) : ℂ := u.1*v.1 + u.2*v.2

def J (u : Vec) : Vec := (u.2,-u.1)

def D (u : Vec) : Vec := (0,u.2)

theorem N_nonneg (u : Vec) : 0 ≤ N u := Real.sqrt_nonneg _

theorem N_sq (u : Vec) : N u ^ 2 = ‖u.1‖^2 + ‖u.2‖^2 := Real.sq_sqrt (by positivity)

@[simp] theorem N_zero : N 0 = 0 := by simp [N]

@[simp] theorem N_J (u : Vec) : N (J u) = N u := by simp [N,J,add_comm]

@[simp] theorem N_neg (u : Vec) : N (-u) = N u := by simp [N]

theorem N_mul (z : ℂ) (u : Vec) : N (z • u) = ‖z‖ * N u := by
  refine (sq_eq_sq₀ (N_nonneg _) (mul_nonneg (norm_nonneg _) (N_nonneg _))).mp ?_
  simp only [N_sq,mul_pow,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,norm_mul]
  ring

theorem N_smul (x : ℝ) (u : Vec) : N (x • u) = |x| * N u := by
  refine (sq_eq_sq₀ (N_nonneg _) (mul_nonneg (abs_nonneg _) (N_nonneg _))).mp ?_
  simp only [N_sq,mul_pow,Prod.smul_fst,Prod.smul_snd,norm_smul,Real.norm_eq_abs]
  ring

theorem N_fst (u : Vec) : ‖u.1‖ ≤ N u := by
  apply (sq_le_sq₀ (norm_nonneg _) (N_nonneg _)).mp
  rw [N_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem N_snd (u : Vec) : ‖u.2‖ ≤ N u := by
  apply (sq_le_sq₀ (norm_nonneg _) (N_nonneg _)).mp
  rw [N_sq]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem N_le (u : Vec) : N u ≤ ‖u.1‖ + ‖u.2‖ := by
  apply (sq_le_sq₀ (N_nonneg _) (by positivity : 0 ≤ ‖u.1‖ + ‖u.2‖)).mp
  rw [N_sq]
  nlinarith [mul_nonneg (norm_nonneg u.1) (norm_nonneg u.2)]

theorem norm_products (u v : Vec) :
    ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖ ≤ N u * N v := by
  apply (sq_le_sq₀ (by positivity : 0 ≤ ‖u.1‖ * ‖v.1‖ + ‖u.2‖ * ‖v.2‖)
    (mul_nonneg (N_nonneg u) (N_nonneg v))).mp
  rw [mul_pow,N_sq,N_sq]
  nlinarith only [sq_nonneg (‖u.1‖ * ‖v.2‖ - ‖u.2‖ * ‖v.1‖)]

theorem dot_le (u v : Vec) : ‖dot u v‖ ≤ N u * N v := by
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul]
  exact norm_products u v

theorem N_triangle (u v : Vec) : N (u+v) ≤ N u + N v := by
  apply (sq_le_sq₀ (N_nonneg _) (add_nonneg (N_nonneg u) (N_nonneg v))).mp
  rw [N_sq,Prod.fst_add,Prod.snd_add]
  refine (add_le_add (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2)
    (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2)).trans ?_
  nlinarith only [N_sq u,N_sq v,norm_products u v]

theorem N_sub (u v : Vec) : N (u-v) ≤ N u + N v := by
  simpa only [sub_eq_add_neg,N_neg] using N_triangle u (-v)

variable {g : ℝ → ℝ} {k t r : ℝ} {P Q : Solution g k (Ioi t)}

def col (Q : Solution g k (Ioi t)) (r : ℝ) : Vec :=
  (Q.field (t*r),Q.velocity (t*r))

def row (P : Solution g k (Ioi t)) (r : ℝ) : Vec :=
  (P.F (t*r),P.B (t*r))

theorem dot_eq (P Q : Solution g k (Ioi t)) (r : ℝ) :
    dot (row P r) (col Q r) = P.W Q (t*r) := rfl

theorem radius (ht : 0 < t) (hr : 1 < r) : t < t*r := lt_mul_of_one_lt_right ht hr

section
open Complex
variable (P : Solution g k (Ioi t))

private lemma field_deriv (hr : t < r) :
    HasDerivAt P.field ((k:ℂ)*P.velocity r/(g r:ℂ)) r := by
  have hd := (P.re.du hr).ofReal_comp.add ((P.im.du hr).ofReal_comp.mul_const I)
  have he : P.field = (fun x => (P.re.u x : ℂ)) + (fun x => (P.im.u x : ℂ) * I) :=
    funext fun _ => mk_eq_add_mul_I _ _
  rw [he]
  refine hd.congr_deriv ?_
  rw [Solution.velocity,mk_eq_add_mul_I]
  push_cast
  ring

private lemma velocity_deriv (ht : 0 ≤ t) (hr : t < r) :
    HasDerivAt P.velocity (-(k:ℂ)*P.field r/(g r:ℂ) - 2*P.velocity r/r) r := by
  have h := ht.trans_lt hr
  have hd := (P.re.dv hr h).ofReal_comp.add ((P.im.dv hr h).ofReal_comp.mul_const I)
  have he : P.velocity = (fun x => (P.re.v x : ℂ)) + (fun x => (P.im.v x : ℂ) * I) :=
    funext fun _ => mk_eq_add_mul_I _ _
  rw [he]
  refine hd.congr_deriv ?_
  rw [Solution.field,mk_eq_add_mul_I,Pi.add_apply]
  push_cast
  ring

end

theorem col_deriv (Q : Solution g k (Ioi t)) (ht : 0 < t) (hr : 1 < r) :
    HasDerivAt (col Q) ((t*k/g (t*r)) • J (col Q r) - (2/r) • D (col Q r)) r := by
  have hd := (field_deriv Q (radius ht hr)).prodMk (velocity_deriv Q ht.le (radius ht hr))
  refine (hd.scomp r ((hasDerivAt_id' r).const_mul t)).congr_deriv ?_
  ext1 <;> simp only [col,J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_sub,Prod.snd_sub,
    Complex.real_smul] <;> push_cast
  · ring
  · have hn := Complex.ofReal_ne_zero.mpr ht.ne'
    have hm := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne'
    rw [div_eq_mul_inv _ (g (t*r):ℂ), div_eq_mul_inv _ (g (t*r):ℂ)]
    field_simp

private theorem F_deriv (P : Solution g k (Ioi t)) (hr : t < r) :
    HasDerivAt P.F ((k:ℂ)*P.B r/(g r:ℂ)) r := by
  have hd := (P.re.dflux hr).ofReal_comp.add
    ((P.im.dflux hr).ofReal_comp.mul_const Complex.I)
  have he : P.F = fun x => -(k:ℂ)*(((x^2*P.re.v x:ℝ):ℂ)+
      ((x^2*P.im.v x:ℝ):ℂ)*Complex.I) := by
    funext x
    rw [Solution.F,Solution.velocity,Complex.mk_eq_add_mul_I]
    push_cast
    ring
  rw [he]
  refine (hd.const_mul (-(k:ℂ))).congr_deriv ?_
  rw [Solution.B,Solution.field,Complex.mk_eq_add_mul_I]
  push_cast
  ring

private theorem B_deriv (P : Solution g k (Ioi t)) (ht : 0 < t) (hr : t < r) :
    HasDerivAt P.B (-(k:ℂ)*P.F r/(g r:ℂ)+2*P.B r/r) r := by
  refine (((((hasDerivAt_id' r).fun_pow 2).const_mul k).ofReal_comp).fun_mul
    (field_deriv P hr)).congr_deriv ?_
  simp only [Solution.F,Solution.B,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  push_cast
  have hn := Complex.ofReal_ne_zero.mpr (ht.trans hr).ne'
  simp only [div_eq_mul_inv]
  field_simp
  ring

theorem row_deriv (P : Solution g k (Ioi t)) (ht : 0 < t) (hr : 1 < r) :
    HasDerivAt (row P) ((t*k/g (t*r)) • J (row P r) + (2/r) • D (row P r)) r := by
  have hd := (F_deriv P (radius ht hr)).prodMk (B_deriv P ht (radius ht hr))
  refine (hd.scomp r ((hasDerivAt_id' r).const_mul t)).congr_deriv ?_
  ext1 <;> simp only [row,J,D,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Complex.real_smul] <;> push_cast
  · ring
  · have hn := Complex.ofReal_ne_zero.mpr ht.ne'
    have hm := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne'
    rw [div_eq_mul_inv _ (g (t*r):ℂ), div_eq_mul_inv _ (g (t*r):ℂ)]
    field_simp

theorem N_col (hi : Incoming Q) (ht : 0 < t) (hr : 1 < r) : N (col Q r) ≤ 2 := by
  have ha := hi.contracts ht (radius ht hr)
  have h₁ := ha.dual 1 0
  have h₂ := ha.dual 0 1
  simp only [one_mul,zero_mul,zero_add,add_zero,one_pow,zero_pow,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true] at h₁ h₂
  apply (sq_le_sq₀ (N_nonneg _) (by norm_num : (0:ℝ) ≤ 2)).mp
  simp only [N_sq,col,← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
  nlinarith

theorem N_row (hg : Speed g t) (ho : Outgoing P) (ht : 0 < t) (hk : 0 < k) (hr : 1 < r) :
    N (row P r) ≤ 100 * (1 + t*k*r) := by
  refine (N_le _).trans ?_
  rcases le_total (k*(t*r)) 1 with h|h
  · refine (Response.row_small hg ho hk (radius ht hr) h).trans ?_
    have hp := zero_lt_one.trans hr
    linarith [show 0 ≤ t*k*r by positivity]
  · refine (Response.row_large hg ho hk (radius ht hr) h).1.trans ?_
    linarith

end HawkingRadiation.WaveCert
