import HawkingRadiation.WaveCertStart

/-! # Free-end normalization and the charged Laurent equation -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer

variable {g : ℝ → ℝ} {k t v R α γ Z ε : ℝ} {P : Solution g k (Ioi t)}

def farPhase (_P : Solution g k (Ioi t)) (R v : ℝ) : ℝ :=
  ∫ s in (1:ℝ)..v, -(t*k*R)/(s^2*g (t*(R/s)))

def exactFar (P : Solution g k (Ioi t)) (R v : ℝ) : Vec :=
  Complex.exp (-Complex.I * (farPhase P R v : ℂ)) • reduced P (R/v)

def farRhs (ρ p : ℝ) (u : Vec) : Vec :=
  ρ • J u + (-Complex.I*ρ) • u + p • ((0,u.1) : Vec)

theorem farPhase_deriv (P : Solution g k (Ioi t)) (hg : Speed g t)
    (ht : 0 < t) (hR : 1 < R) (hv : v ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (farPhase P R) (-(t*k*R)/(v^2*g (t*(R/v)))) v := by
  let f (s : ℝ) := -(t*k*R)/(s^2*g (t*(R/s)))
  have h (s : ℝ) (hs : s ∈ Ioo (0:ℝ) R) : ContinuousAt f s := by
    have hu := radius ht ((one_lt_div hs.1).mpr hs.2)
    have hc : ContinuousAt (fun z : ℝ => t*(R/z)) s :=
      continuousAt_const.mul (continuousAt_const.div continuousAt_id hs.1.ne')
    exact continuousAt_const.div
      ((continuousAt_id.pow 2).mul ((hg.diff hu).continuousAt.comp (f := fun z : ℝ => t*(R/z)) hc))
      (mul_ne_zero (pow_ne_zero _ hs.1.ne') (hg.pos hu).ne')
  have hv' : v ∈ Ioo (0:ℝ) R := ⟨hv.1,hv.2.trans_lt hR⟩
  have hc : ContinuousOn f (uIcc 1 v) := by
    rw [uIcc_of_ge hv.2]
    exact fun x hx => (h x ⟨hv.1.trans_le hx.1,hx.2.trans_lt hR⟩).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo h _ hv') (h _ hv')

theorem reduced_deriv (P : Solution g k (Ioi t)) (hg : Speed g t) (ht : 0 < t)
    (hk : 0 < k) {r : ℝ} (hr : 1 < r) :
    HasDerivAt (reduced P) ((t*k/g (t*r)) • J (reduced P r) +
      (deriv g (t*r)/(k*r)) • ((0,(reduced P r).1):Vec)) r := by
  let x := t*r
  have hx := radius ht hr
  have dy : HasDerivAt P.reducedField ((k:ℂ)*P.reducedVelocity x/(g x:ℂ)) x := by
    have hd := (P.re.dY hg hk hx).ofReal_comp.add
      ((P.im.dY hg hk hx).ofReal_comp.mul_const Complex.I)
    have he : P.reducedField = (fun z => (P.re.Y z : ℂ)) +
        (fun z => (P.im.Y z : ℂ) * Complex.I) :=
      funext fun _ => Complex.mk_eq_add_mul_I _ _
    rw [he]
    refine hd.congr_deriv ?_
    rw [Solution.reducedVelocity,Complex.mk_eq_add_mul_I]
    unfold x
    push_cast
    ring
  have dz : HasDerivAt P.reducedVelocity
      (((deriv g x:ℝ):ℂ)*P.reducedField x/((k:ℂ)*x) - (k:ℂ)*P.reducedField x/(g x:ℂ)) x := by
    have hd := (P.re.dZ hg hk hx).ofReal_comp.add
      ((P.im.dZ hg hk hx).ofReal_comp.mul_const Complex.I)
    have he : P.reducedVelocity = (fun z => (P.re.Z z : ℂ)) +
        (fun z => (P.im.Z z : ℂ) * Complex.I) :=
      funext fun _ => Complex.mk_eq_add_mul_I _ _
    rw [he]
    refine hd.congr_deriv ?_
    rw [Solution.reducedField,Complex.mk_eq_add_mul_I]
    unfold x
    push_cast
    ring
  refine ((dy.prodMk dz).scomp r ((hasDerivAt_id' r).const_mul t)).congr_deriv ?_
  ext1 <;> simp only [x,reduced,J,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Complex.real_smul] <;> push_cast
  · ring
  · have hn := Complex.ofReal_ne_zero.mpr ht.ne'
    have hm := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hr).ne'
    have hl := Complex.ofReal_ne_zero.mpr hk.ne'
    have hg' := Complex.ofReal_ne_zero.mpr (hg.pos hx).ne'
    field_simp
    ring

theorem farF_deriv (α γ v : ℝ) :
    HasDerivAt (farF α γ) (farG α γ v) v := by
  refine ((((hasDerivAt_id' v).const_mul α).const_sub 1).fun_add
    (((hasDerivAt_id' v).fun_pow 2).const_mul γ)).congr_deriv ?_
  simp only [farG,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  ring

theorem far_deriv (hg : Speed g t) (ht : 0 < t) (hR : 1 < R)
    (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y) (hv : v ∈ Ioo (0:ℝ) 1) :
    deriv g (t*(R/v)) * (-t*R/v^2) = farG α γ v := by
  have hr := radius ht ((one_lt_div hv.1).mpr (hv.2.trans hR))
  have hd : HasDerivAt (fun y => t*(R/y)) (-t*R/v^2) v := by
    refine ((((hasDerivAt_const _ R).div (hasDerivAt_id' v) hv.1.ne').const_mul t)).congr_deriv ?_
    ring
  have h := (hg.diff hr).hasDerivAt.comp v hd
  refine h.unique ((farF_deriv α γ v).congr_of_eventuallyEq ?_)
  filter_upwards [isOpen_Ioo.mem_nhds hv] with y hy using hf y (Ioo_subset_Ioc_self hy)

theorem exactFar_deriv_raw (P : Solution g k (Ioi t)) (hg : Speed g t) (ht : 0 < t)
    (hk : 0 < k) (hR : 1 < R) (hv : v ∈ Ioc (0:ℝ) 1) :
    HasDerivAt (exactFar P R)
      (farRhs (-(t*k*R)/(v^2*g (t*(R/v)))) (-(deriv g (t*(R/v)))/(k*v))
        (exactFar P R v)) v := by
  have hr := (one_lt_div hv.1).mpr (hv.2.trans_lt hR)
  have he := (farPhase_deriv P hg ht hR hv).ofReal_comp.const_mul (-Complex.I)
  have hv' : HasDerivAt (fun z => R/z) (-R/v^2) v := by
    refine ((hasDerivAt_const _ R).div (hasDerivAt_id' v) hv.1.ne').congr_deriv ?_
    ring
  have hd := (reduced_deriv P hg ht hk hr).scomp v hv'
  have hg' := Complex.ofReal_ne_zero.mpr (hg.pos (radius ht hr)).ne'
  have hk' := Complex.ofReal_ne_zero.mpr hk.ne'
  have hR' := Complex.ofReal_ne_zero.mpr (zero_lt_one.trans hR).ne'
  have hn := Complex.ofReal_ne_zero.mpr hv.1.ne'
  refine (he.cexp.smul hd).congr_deriv ?_
  ext1 <;> simp only [farRhs,exactFar,J,Function.comp_apply,Prod.smul_fst,Prod.smul_snd,
    Prod.fst_add,Prod.snd_add,smul_eq_mul,Complex.real_smul] <;> push_cast <;>
      field_simp <;> ring

theorem exactFar_deriv (P : Solution g k (Ioi t)) (hg : Speed g t) (ht : 0 < t)
    (hk : 0 < k) (hR : 1 < R) (hf : ∀ y ∈ Ioc (0:ℝ) 1, g (t*(R/y)) = farF α γ y)
    (hv : v ∈ Ioo (0:ℝ) 1) :
    HasDerivAt (exactFar P R)
      (farRhs (-(t*k*R)/(v^2*farF α γ v)) (v*farG α γ v/(t*k*R))
        (exactFar P R v)) v := by
  have hd := exactFar_deriv_raw P hg ht hk hR (Ioo_subset_Ioc_self hv)
  have hv' := hv.1
  have hR' := zero_lt_one.trans hR
  have he : -(deriv g (t*(R/v)))/(k*v) = v*farG α γ v/(t*k*R) := by
    rw [← far_deriv hg ht hR hf hv]
    field_simp
  rwa [hf v (Ioo_subset_Ioc_self hv),he] at hd

theorem exactFar_close (ho : Outgoing P) (ht : 0 < t) (hR : 1 < R) (hε : 0 < ε) :
    ∀ᶠ v in 𝓝[>] (0:ℝ), Close (exactFar P R v) (free 1) ε := by
  have hr : Tendsto (fun v => R/v) (𝓝[>] (0:ℝ)) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_inv_nhdsGT_zero.const_mul_atTop (zero_lt_one.trans hR)
  filter_upwards [hr.eventually (close_reduced ho ht hε)] with v h
  exact h.rotate (by simp [Complex.norm_exp])

theorem exactFar_one (P : Solution g k (Ioi t)) (R : ℝ) :
    exactFar P R 1 = reduced P R := by
  simp [exactFar,farPhase]

theorem farRhs_sub (ρ p : ℝ) (u w : Vec) (z : ℂ) :
    z • farRhs ρ p u - farRhs ρ p w = farRhs ρ p (z • u - w) := by
  ext1 <;> simp only [farRhs,J,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,
    Prod.fst_sub,Prod.snd_sub,smul_eq_mul,Complex.real_smul] <;> ring

end HawkingRadiation.WaveCert
