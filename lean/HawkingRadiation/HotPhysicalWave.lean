import HawkingRadiation.FiniteFlow
import HawkingRadiation.Wall

/-! Compare the actual spherical waves with the finite transfer equation.
The omitted common propagation phase disappears in a conserved modulus. -/
noncomputable section
namespace HawkingRadiation.Uniform

open Complex Set Transfer

variable {g : ℝ → ℝ} {k a b t r : ℝ}

def leftWave (P : Solution g k (Ioi t)) (r : ℝ) :=
  (r:ℂ)/2 * (P.field r + I*P.velocity r)

def rightWave (P : Solution g k (Ioi t)) (r : ℝ) :=
  (r:ℂ)/2 * (P.field r - I*P.velocity r)

variable (P Q : Solution g k (Ioi t))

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

lemma leftWave_deriv (ht : 0 ≤ t) (hr : t < r) :
    HasDerivAt (leftWave P)
      (rightWave P r/r - I*((k/g r:ℝ):ℂ)*leftWave P r) r := by
  have hn := ofReal_ne_zero.mpr (ht.trans_lt hr).ne'
  refine ((((hasDerivAt_id' r).ofReal_comp.div_const 2).mul
    ((field_deriv P hr).add ((velocity_deriv P ht hr).const_mul I)))).congr_deriv ?_
  unfold leftWave rightWave
  simp only [Pi.add_apply,ofReal_one,ofReal_div]
  rw [div_eq_mul_inv _ (g r:ℂ), div_eq_mul_inv _ (g r:ℂ), div_eq_mul_inv _ (g r:ℂ)]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma rightWave_deriv (ht : 0 ≤ t) (hr : t < r) :
    HasDerivAt (rightWave P)
      (leftWave P r/r + I*((k/g r:ℝ):ℂ)*rightWave P r) r := by
  have hn := ofReal_ne_zero.mpr (ht.trans_lt hr).ne'
  refine ((((hasDerivAt_id' r).ofReal_comp.div_const 2).mul
    ((field_deriv P hr).sub ((velocity_deriv P ht hr).const_mul I)))).congr_deriv ?_
  unfold leftWave rightWave
  simp only [Pi.sub_apply,ofReal_one,ofReal_div]
  rw [div_eq_mul_inv _ (g r:ℂ), div_eq_mul_inv _ (g r:ℂ), div_eq_mul_inv _ (g r:ℂ)]
  field_simp
  ring_nf
  simp only [I_sq]
  ring

lemma wave_incident (hk : 0 < k) (r : ℝ) :
    P.incident Q r = rightWave P r*leftWave Q r - leftWave P r*rightWave Q r := by
  have hn := ofReal_ne_zero.mpr hk.ne'
  unfold Solution.incident Solution.W Solution.F Solution.B leftWave rightWave
  push_cast
  field_simp
  ring

lemma wave_flux (ho : Outgoing P) (ht : 0 ≤ t) (hr : t < r) :
    ‖leftWave P r‖ ≤ ‖rightWave P r‖ := by
  have h : ‖rightWave P r‖^2 - ‖leftWave P r‖^2 = 1 := by
    rw [← normSq_eq_norm_sq,← normSq_eq_norm_sq,rightWave,leftWave,
      normSq_mul,normSq_mul,normSq_div,normSq_ofReal,show normSq 2 = 4 by norm_num [normSq_apply]]
    have he := ho.area ht hr
    simp only [normSq_apply, wedge, add_re, add_im, sub_re, sub_im, mul_re, mul_im, I_re, I_im]
      at he ⊢
    linarith
  nlinarith [norm_nonneg (leftWave P r),norm_nonneg (rightWave P r)]

private lemma phase_norm {z : ℝ → ℂ} {v : ℝ}
    (h : HasDerivAt z (I*v*z r) r) :
    HasDerivAt (fun x => ‖z x‖^2) 0 r := by
  refine h.norm_sq.congr_deriv ?_
  simp
  ring

theorem finite_pairing (ht : 0 ≤ t) (ha : t < a) (p : LeadFlow a b (k:ℂ))
    (hv : p.v = fun R => 1/g R) :
    ‖p.a b*rightWave P b-p.b b*leftWave P b‖ = ‖rightWave P a‖ := by
  let Z (x : ℝ) := p.a x*rightWave P x-p.b x*leftWave P x
  have hc : ContinuousOn (fun x => ‖Z x‖^2) (Icc a b) := by
    have hl : ContinuousOn (leftWave P) (Icc a b) :=
      fun x hx => (leftWave_deriv P ht (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    have hr : ContinuousOn (rightWave P) (Icc a b) :=
      fun x hx => (rightWave_deriv P ht (ha.trans_le hx.1)).continuousAt.continuousWithinAt
    exact ((p.ca.mul hr).sub (p.cb.mul hl)).norm.pow 2
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (fun y => ‖Z y‖^2) 0 x := by
    have h := ha.trans hx.1
    apply phase_norm (v := k/g x)
    refine (((p.da x hx).mul (rightWave_deriv P ht h)).sub
      ((p.db x hx).mul (leftWave_deriv P ht h))).congr_deriv ?_
    unfold Z
    rw [hv]
    push_cast
    ring
  have he : ‖Z b‖^2 = ‖Z a‖^2 := by
    rcases p.order.eq_or_lt with he | he
    · rw [he]
    obtain ⟨x,_,hh⟩ := exists_hasDerivAt_eq_slope (fun x => ‖Z x‖^2) (fun _ => 0) he hc hd
    exact sub_eq_zero.mp ((div_eq_zero_iff.mp hh.symm).resolve_right (sub_pos.mpr he).ne')
  have hf : ‖Z b‖ = ‖Z a‖ := by nlinarith [norm_nonneg (Z b),norm_nonneg (Z a)]
  simpa only [Z,p.a₀,p.b₀,one_mul,zero_mul,sub_zero] using hf

end HawkingRadiation.Uniform
