import HawkingRadiation.FreedomShellGeometry

/-! # Attaching a layer of matter at vanishing radial pressure -/

open Filter Set Real MeasureTheory
open scoped Topology ContDiff
noncomputable section

namespace HawkingRadiation.Freedom

namespace Shell

def f (e : Exterior) (b R r : ℝ) := e.f r-rise b R r/r
def A (e : Exterior) (m b R r : ℝ) := lapse m b R r * e.A r
def E (e : Exterior) (b R r : ℝ) := e.E r+deriv (rise b R) r/2
def S (e : Exterior) (m b R r : ℝ) := e.S r+rate m b R r*(m+rise b R r)/4

variable {e : Exterior} {m b R r : ℝ} (h : Parameters e m b R)
include h

omit h in
lemma interior (hr : r < R) :
    f e b R r = e.f r ∧ E e b R r = e.E r ∧ S e m b R r = e.S r ∧ rate m b R r = 0 := by
  simp [f,E,S,rate,(left hr).1,(left hr).2]

lemma exterior (hr : R ≤ r) :
    f e b R r = (r-m-rise b R r)/r ∧ E e b R r = deriv (rise b R) r/2 ∧
    e.P r = 0 ∧ S e m b R r = rate m b R r*(m+rise b R r)/4 := by
  have hp : 0 < r := by linarith [h.distant]
  obtain ⟨hm,_,he,hp',hs⟩ := h.vacuum r (h.distant.le.trans hr)
  unfold Exterior.M at hm
  refine ⟨?_,by rw [E,he,zero_add],hp',by rw [S,hs,zero_add]⟩
  unfold f
  field_simp
  linarith

lemma f_pos (hr : 1 < r) : 0 < f e b R r := by
  rcases lt_or_ge r R with hx|hx
  · rw [(interior (e := e) (b := b) (m := m) hx).1]
    exact e.f_pos hr
  rw [(exterior h hx).1]
  exact div_pos (by linarith [h.distant,far h hx]) (by linarith)

lemma tangential (hr : 1 ≤ r) : |S e m b R r| ≤ E e b R r := by
  rcases lt_or_ge r R with hx|hx
  · obtain ⟨_,he,hs,_⟩ := interior (e := e) (b := b) (m := m) hx
    rw [he,hs]
    exact e.tangential hr
  obtain ⟨_,he,_,hs⟩ := exterior h hx
  have hm := m_pos h
  have hd := deriv_pos h r
  have hu := (rise_bounds h r).1
  have hv := (rise_bounds h r).2
  have hf : 0 < r-m-rise b R r := by linarith [h.distant,far h hx]
  rw [hs,he,rate,abs_of_nonneg (by positivity)]
  field_simp
  nlinarith [h.spare,mul_le_mul_of_nonneg_left (show m+rise b R r ≤ 4*(r-m-rise b R r)
    by linarith [h.spare]) hd]

omit h in
lemma df (hr : 1 < r) :
    HasDerivAt (f e b R) ((1-f e b R r-2*E e b R r)/r) r := by
  have hp := zero_lt_one.trans hr
  have hd := ((smooth_rise b R).differentiable (by simp) r).hasDerivAt
  refine ((e.df hr).fun_sub (hd.fun_div (hasDerivAt_id' r) hp.ne')).congr_deriv ?_
  unfold f E
  field_simp
  ring

lemma dA (hr : 1 < r) :
    HasDerivAt (A e m b R) (A e m b R r*((E e b R r+e.P r)/f e b R r)/r) r := by
  have hp := zero_lt_one.trans hr
  have hd : HasDerivAt (lapse m b R) (lapse m b R r * rate m b R r) r := (dshift h r).exp
  refine (hd.fun_mul (e.dA hr)).congr_deriv ?_
  unfold A
  rcases lt_or_ge r R with hx|hx
  · obtain ⟨hf,he,_,hz⟩ := interior (e := e) (b := b) (m := m) hx
    rw [hf,he,hz]
    ring
  obtain ⟨hf,he,hp',_⟩ := exterior h hx
  have hs : 0 < r-m-rise b R r := by linarith [far h hx,h.distant]
  rw [hf,he,hp',(h.vacuum r (h.distant.le.trans hx)).2.2.1,rate]
  simp only [add_zero,zero_div,mul_zero]
  field_simp

lemma dP (hr : 1 < r) :
    HasDerivAt e.P ((2*S e m b R r-((E e b R r+e.P r)/f e b R r)*
      (1-f e b R r+2*e.P r)/2)/r) r := by
  refine (e.dP hr).congr_deriv ?_
  rcases lt_or_ge r R with hx|hx
  · obtain ⟨hf,he,hs,_⟩ := interior (e := e) (b := b) (m := m) hx
    rw [hf,he,hs]
  obtain ⟨hf,he,hp,hs⟩ := exterior h hx
  have hv := h.vacuum r (h.distant.le.trans hx)
  have ht : 0 < r-m-rise b R r := by linarith [far h hx,h.distant]
  have hr' := zero_lt_one.trans hr
  rw [hf,he,hs,hp,hv.2.2.1,hv.2.2.2.2,rate]
  simp only [add_zero,zero_div,mul_zero,zero_mul,sub_zero]
  field_simp
  ring

def attach (h : Parameters e m b R) : Exterior where
  f := f e b R
  A := A e m b R
  E := E e b R
  S := S e m b R
  P := e.P
  cf := e.cf.sub ((smooth_rise b R).continuous.continuousOn.div continuousOn_id
    (fun _ hx => (zero_lt_one.trans_le (mem_Ici.mp hx)).ne'))
  cA := (smooth_shift h).exp.continuous.continuousOn.mul e.cA
  cP := e.cP
  horizon := ((interior (e := e) (b := b) (m := m) (show 1 < R by linarith [h.distant])).1).trans
    e.horizon
  regular := by rw [(interior (e := e) (b := b) (m := m)
    (show 1 < R by linarith [h.distant])).2.1,e.regular]
  nondegenerate := e.nondegenerate
  f_pos := fun hr => f_pos h hr
  A_pos := fun hr => mul_pos (exp_pos _) (e.A_pos hr)
  normalized := by
    refine e.normalized.congr' ?_
    filter_upwards [eventually_gt_atTop (R+1)] with x hx
    rw [A,lapse,shift_right hx,exp_zero,one_mul]
  radial := fun hr => (e.radial hr).trans (le_add_of_nonneg_right
    (div_nonneg (deriv_pos h _) (by norm_num)))
  tangential := fun hr => tangential h hr
  df := fun hr => df hr
  dA := fun hr => dA h hr
  dP := fun hr => dP h hr

lemma smooth (he : Layer.Smooth e) : Layer.Smooth (attach h) := by
  refine ⟨he.1.sub ((smooth_rise b R).contDiffOn.div contDiffOn_id
    (fun _ hx => (mem_Ioi.mp hx).ne')), (smooth_shift h).exp.contDiffOn.mul he.2.1,
    he.2.2.1.add ((smooth_deriv b R).contDiffOn.div_const 2),he.2.2.2.1,?_⟩
  exact he.2.2.2.2.add (((smooth_rate h).contDiffOn.mul
    (contDiffOn_const.add (smooth_rise b R).contDiffOn)).div_const _)

lemma inside : Inside e (attach h) R (lapse m b R 1) := by
  refine ⟨h.distant,exp_pos _,(bounds h).2,?_,?_⟩
  · change lapse m b R 1*e.A 1*(1+2*e.P 1) = _
    rw [mul_assoc]; rfl
  intro r hr
  have hf : f e b R r = e.f r := by
    rw [f,rise,smoothTransition.zero_of_nonpos (sub_nonpos.mpr hr.2),mul_zero,zero_div,sub_zero]
  have ha : (attach h).A r = lapse m b R 1*e.A r := by
    change exp (shift m b R r)*e.A r = _
    rw [shift_left h hr.2]; rfl
  refine ⟨ha,?_⟩
  rw [Exterior.g,ha,mul_assoc]
  exact congrArg (fun z => lapse m b R 1*(e.A r*z)) hf

lemma mass : Tendsto (attach h).M atTop (𝓝 (m+b)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (R+1)] with r hr
  have hp : 0 < r := by linarith [h.distant]
  change m+b = r*(1-f e b R r)
  rw [(exterior h (show R ≤ r by linarith)).1,(right hr).1]
  field_simp
  ring

lemma density : (attach h).E 1 = e.E 1 :=
  (interior (e := e) (b := b) (m := m) (show 1 < R by linarith [h.distant])).2.1

end Shell
end HawkingRadiation.Freedom
