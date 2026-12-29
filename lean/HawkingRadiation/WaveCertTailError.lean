import HawkingRadiation.WaveCertTailCheck

/-! # Stability of tail certificates under varying physical coefficients -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack Polynomial

def tol : ℝ := 1/10^28

structure TailData.Accurate (d : TailData) (x Z α γ a b : ℝ) : Prop where
  z : |Z - d.z.real x| ≤ tol
  α : |α - dyad d.α| ≤ tol
  γ : |γ - dyad d.γ| ≤ tol
  a : |a - dyad d.a| ≤ tol
  b : |b - dyad d.b| ≤ tol

structure Mild (m : ℝ → ℂ) (y : ℝ) : Prop where
  val : ‖m y‖ ≤ 2*10^9
  speed : ‖deriv m y‖ ≤ 2*10^9
  bend : ‖deriv (deriv m) y‖ ≤ 2*10^9

variable {n : ℕ} {x y Z Z' α γ α' γ' f f' g g' a b c e : ℝ}
  {p q : Trace} {P Q : Pair} {m u : ℝ → ℂ}

theorem Trace.Rep.mild (h : p.Rep n P) (hn : n ≤ 128)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) : Mild (P.val x) y := by
  constructor
  · exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add
      (h.re.tight.bounded hn hx hy) (h.im.tight.bounded hn hx hy)).trans_eq (by ring))
  · rw [Pair.deriv_val]
    exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add
      (h.re.tight.derivBound hn hx hy) (h.im.tight.derivBound hn hx hy)).trans_eq (by ring))
  rw [Pair.deriv_val,Pair.deriv_val]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans ((add_le_add
    (h.re.tight.accelBound hn hx hy) (h.im.tight.accelBound hn hx hy)).trans_eq (by ring))

theorem far_change_error (ha : |α-α'| ≤ tol) (hc : |γ-γ'| ≤ tol) (hy : |y| ≤ 1) :
    |farChange α γ y - farChange α' γ' y| ≤ 2*tol := by
  rw [show farChange α γ y - farChange α' γ' y =
    (γ-γ')*y^2 - (α-α')*y by unfold farChange; ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_pow,abs_mul]
  have hp : 0 ≤ tol := by unfold tol; positivity
  exact (add_le_add (mul_le_mul hc (pow_le_one₀ (abs_nonneg _) hy) (by positivity) hp)
    (mul_le_mul ha hy (abs_nonneg _) hp)).trans_eq (by ring)

theorem far_f_error (ha : |α-α'| ≤ tol) (hc : |γ-γ'| ≤ tol) (hy : |y| ≤ 1) :
    |farF α γ y - farF α' γ' y| ≤ 2*tol := by
  rw [show farF α γ y - farF α' γ' y =
    farChange α γ y - farChange α' γ' y by unfold farF farChange; ring]
  exact far_change_error ha hc hy

theorem far_g_error (ha : |α-α'| ≤ tol) (hc : |γ-γ'| ≤ tol) (hy : |y| ≤ 1) :
    |farG α γ y - farG α' γ' y| ≤ 3*tol := by
  rw [show farG α γ y - farG α' γ' y =
    2*((γ-γ')*y) - (α-α') by unfold farG; ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hp : 0 ≤ tol := by unfold tol; positivity
  linarith only [mul_le_mul hc hy (abs_nonneg _) hp,ha]


theorem scale_norm {s r b : ℝ} {w : ℂ} (ha : |s| ≤ r) (hw : ‖w‖ ≤ b) :
    ‖(s:ℂ)*w‖ ≤ r*b := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul ha hw (norm_nonneg _) ((abs_nonneg _).trans ha)

theorem farL_error (hm : Mild m y) (hy : |y| ≤ 1) (hf : |f-f'| ≤ 2*tol)
    (hg : |g-g'| ≤ 3*tol) :
    ‖farL f g y m - farL f' g' y m‖ ≤ 24*10^9*tol := by
  have ha : |y^2*(f-f')| ≤ 2*tol := by
    rw [abs_mul,abs_pow]
    exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hy)).trans hf
  have hb : |y*(g-g')| ≤ 3*tol := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hy).trans hg
  have hc : |2*y*(f-f')+y^2*(g-g')| ≤ 7*tol := by
    refine (abs_add_le ..).trans ?_
    rw [mul_assoc,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_mul,abs_pow]
    linarith only [mul_le_of_le_one_left (abs_nonneg (f-f')) hy,
      mul_le_of_le_one_left (abs_nonneg (g-g')) (pow_le_one₀ (abs_nonneg _) hy (n := 2)),
      hf,hg]
  rw [show farL f g y m - farL f' g' y m =
    ((2*y*(f-f')+y^2*(g-g'):ℝ):ℂ)*deriv m y +
    ((y^2*(f-f'):ℝ):ℂ)*deriv (deriv m) y + ((y*(g-g'):ℝ):ℂ)*m y by
      unfold farL; push_cast; ring]
  exact (norm_add_le ..).trans ((add_le_add ((norm_add_le ..).trans
    (add_le_add (scale_norm hc hm.speed) (scale_norm ha hm.bend)))
    (scale_norm hb hm.val)).trans_eq (by ring))

theorem farRes_error (hm : Mild m y) (hy : |y| ≤ 1) (hz : |Z-Z'| ≤ tol)
    (ha : |α-α'| ≤ tol) (hc : |γ-γ'| ≤ tol) :
    ‖farRes Z α γ y m - farRes Z' α' γ' y m‖ ≤ 28*10^9*tol := by
  rw [show farRes Z α γ y m - farRes Z' α' γ' y m =
    2*Complex.I*(((Z-Z':ℝ):ℂ)*deriv m y) -
      (farL (farF α γ y) (farG α γ y) y m - farL (farF α' γ' y) (farG α' γ' y) y m)
      by unfold farRes; push_cast; ring]
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_I,Complex.norm_ofNat,mul_one]
  linarith only [scale_norm hz hm.speed,farL_error hm hy (far_f_error ha hc hy)
    (far_g_error ha hc hy)]



theorem row_error (hm : Mild m 1) (hu : Mild u 1) (hz : |Z-Z'| ≤ tol)
    (ha : |α-α'| ≤ tol) (hc : |γ-γ'| ≤ tol)
    (hd : |a-c| ≤ tol) (hb : |b-e| ≤ tol) :
    N (farRowChange Z α γ a b m u - farRowChange Z' α' γ' c e m u) ≤ 20*10^9*tol := by
  let L : ℂ := ((farF α γ 1 - farF α' γ' 1 : ℝ):ℂ)*(u 1 + deriv u 1)
  let M : ℂ := ((farChange a b 1 - farChange c e 1 : ℝ):ℂ)*(m 1 + deriv m 1)
  let K : ℂ := ((Z-Z':ℝ):ℂ)*u 1
  have hL : ‖L‖ ≤ 8*10^9*tol :=
    (scale_norm (far_f_error ha hc (by norm_num : |(1:ℝ)| ≤ 1))
      ((norm_add_le ..).trans (add_le_add hu.val hu.speed))).trans_eq (by ring)
  have hM : ‖M‖ ≤ 8*10^9*tol :=
    (scale_norm (far_change_error hd hb (by norm_num : |(1:ℝ)| ≤ 1))
      ((norm_add_le ..).trans (add_le_add hm.val hm.speed))).trans_eq (by ring)
  have hK : ‖K‖ ≤ 2*10^9*tol := (scale_norm hz hu.val).trans_eq (by ring)
  rw [show farRowChange Z α γ a b m u - farRowChange Z' α' γ' c e m u =
    (L + M - Complex.I*K,K) by
      ext1 <;> simp only [farRowChange,Prod.fst_sub,Prod.snd_sub,L,M,K] <;> push_cast <;> ring]
  refine (N_le _).trans ?_
  change ‖L + M - Complex.I*K‖ + ‖K‖ ≤ _
  refine (add_le_add (norm_sub_le ..) hK).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul]
  linarith only [norm_add_le L M,hL,hM,hK]

variable {d : TailData}

theorem TailData.Accurate.error (h : d.Accurate x Z α γ a b) (hn : n ≤ 128)
    (hd : d.fit) (hp : p.Rep n P) (hq : q.Rep n Q) (hr : d.res n p q)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    ‖farRes Z α γ y (P.val x) - farL (farChange a b y) (farG a b y) y (Q.val x)‖ ≤
      1/10^15 := by
  have h₁ := farRes_error (hp.mild hn hx hy) hy h.z h.α h.γ
  have h₂ := farL_error (hq.mild hn hx hy) hy (far_change_error h.a h.b hy) (far_g_error h.a h.b hy)
  have h₃ := TailData.residual hn hd hp hq hr hx hy
  rw [show farRes Z α γ y (P.val x) - farL (farChange a b y) (farG a b y) y (Q.val x) =
    (farRes Z α γ y (P.val x) - farRes (d.z.real x) (dyad d.α) (dyad d.γ) y (P.val x)) -
    (farL (farChange a b y) (farG a b y) y (Q.val x) -
      farL (farChange (dyad d.a) (dyad d.b) y) (farG (dyad d.a) (dyad d.b) y) y (Q.val x)) +
    (farRes (d.z.real x) (dyad d.α) (dyad d.γ) y (P.val x) -
      farL (farChange (dyad d.a) (dyad d.b) y) (farG (dyad d.a) (dyad d.b) y) y (Q.val x))
    by abel]
  exact (norm_add_le ..).trans ((add_le_add ((norm_sub_le ..).trans (add_le_add h₁ h₂))
    h₃).trans (by norm_num [tol]))

theorem TailData.Accurate.edge {s : State} {w : Vec} (h : d.Accurate x Z α γ a b)
    (hn : n ≤ 128) (hd : d.fit) (hp : p.Rep n P) (hq : q.Rep n Q)
    (hr : endCheck n (d.edge p q) s) (hx : |x| ≤ 1) (hs : s.Valid n x w) :
    N (farRowChange Z α γ a b (Q.val x) (P.val x) - w) ≤ 1/10^16 := by
  have hy : |(1:ℝ)| ≤ 1 := by norm_num
  have h₁ := row_error (hq.mild hn hx hy) (hp.mild hn hx hy) h.z h.α h.γ h.a h.b
  have h₂ := TailData.row hn hd hp hq hr hx hs
  rw [← sub_add_sub_cancel _ (farRowChange (d.z.real x) (dyad d.α) (dyad d.γ)
    (dyad d.a) (dyad d.b) (Q.val x) (P.val x))]
  exact (N_triangle ..).trans ((add_le_add h₁ h₂).trans (by norm_num [tol]))

end HawkingRadiation.WaveCert
