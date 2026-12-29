import HawkingRadiation.AngularGreenPoisson

/-!
# A transmission budget weighted by the interior transfer

The current of the left wave forces at least one of its values at
radii 2 and 3 to be large when the transfer across that shell is large.
The two local Green function budgets control those values in the incident
normalization. In particular no condition on exterior turning points is
needed.
-/
noncomputable section
namespace HawkingRadiation.Angular.Green
open Set Filter Complex MeasureTheory
open scoped Topology ComplexConjugate

def transfer (e : Exterior) (Λ w : ℝ) := |(basis e Λ 0 1 w).u 3|

def incident (e : Exterior) (Λ a b w : ℝ) :=
  let X := leftWave e Λ a w
  (w^2*b^2*‖X.u b‖^2 + ‖X.p b‖^2/b^2) + 2*w^2*a^2

def cost (e : Exterior) (Λ w D : ℝ) := w^3 * transfer e Λ w / D / (w^2+1)

variable {e : Exterior} {Λ a b r w : ℝ}
namespace Segment
variable (h : Segment e Λ a b)
include h

lemma realJ (w : ℝ) (hr : r ∈ Icc a b) :
    J w (leftWave e Λ a w) r = -(w^2*a^2) := by
  rw [(h.waveODE w a (-(a^2))).current rfl hr,h.startJ,norm_real,Real.norm_eq_abs,sq_abs]

lemma incident_eq (w : ℝ) (hr : r ∈ Icc a b) :
    ‖W (leftWave e Λ a w) (rightWave e Λ a b w) r‖^2 = b^2 * incident e Λ a b w := by
  have hb := right_mem_Icc.mpr h.order
  have hb' := zero_lt_one.trans (h.left.trans_le h.order)
  have he {t} (ht : t ∈ Icc a b) := (h.waveODE w a (-(a^2))).wronskian (h.waveODE w b (b^2)) ht
  rw [he hr,← he hb]
  obtain ⟨hu,hp⟩ := h.anchor w hb (b^2)
  rw [W,hu,hp]
  have hh := h.realJ w hb
  simp only [incident,J,← normSq_eq_norm_sq,normSq_apply,sub_re,sub_im,
    mul_re,mul_im,I_re,I_im,conj_re,conj_im,ofReal_re,ofReal_im,
    zero_mul,mul_zero,one_mul,mul_one,zero_add,add_zero,sub_zero] at hh ⊢
  field_simp
  linear_combination -2*b^2*hh

lemma right_mass (hw : 0 < w) (hr : r ∈ Icc a b) :
    w^2*‖(leftWave e Λ a w).u r‖^2 / incident e Λ a b w ≤ (Z e Λ a b r w).re := by
  have hb := right_mem_Icc.mpr h.order
  have hb' := zero_lt_one.trans (h.left.trans_le h.order)
  have he {t} (ht : t ∈ Icc a b) := (h.waveODE w b (b^2)).current rfl ht
  have hj : J w (rightWave e Λ a b w) r = w^2*b^2 := by
    rw [he hr,← he hb,h.endJ,norm_real,Real.norm_eq_abs,sq_abs]
  have hd : 0 < incident e Λ a b w := by
    have := zero_lt_one.trans h.left
    unfold incident
    positivity
  rw [real_Z,h.incident_eq w hr,hj,h.realJ w hr,div_le_div_iff₀ hd (by positivity)]
  linarith only [mul_nonneg (mul_nonneg (sq_nonneg ‖(rightWave e Λ a b w).u r‖)
    (mul_nonneg (sq_nonneg w) (sq_nonneg a))) hd.le]

lemma shell (h₂ : 2 ∈ Icc a b) (h₃ : 3 ∈ Icc a b) (hw : 0 < w) :
    w*transfer e Λ w ≤ ‖(leftWave e Λ a w).u 2‖^2 + ‖(leftWave e Λ a w).u 3‖^2 := by
  let X := leftWave e Λ a w
  let F := basis e Λ 1 0 w
  let G := basis e Λ 0 1 w
  have hx : ODE e Λ a b w X := h.waveODE _ _ _
  have he : X.u 3 = X.u 2*F.u 3+X.p 2*G.u 3 := by
    have hh := h.unique (r := 3) hx ((h.lifted F).lin (h.lifted G) (X.u 2) (X.p 2)) h₂
    exact (hh (by simp [F,G,combine,lift,(basis_start e Λ 1 0 w).1,(basis_start e Λ 0 1 w).1])
      (by simp [F,G,combine,lift,(basis_start e Λ 1 0 w).2,(basis_start e Λ 0 1 w).2]) h₃).1
  have hu : (conj (X.u 2) * X.u 3).im = -(w*a^2*G.u 3) := by
    have hj : J w X 2 = -(w^2*a^2) := h.realJ w h₂
    rw [he]
    simp only [J,conj_re,conj_im,mul_im,mul_re,add_im,add_re,ofReal_re,ofReal_im] at hj ⊢
    apply mul_left_cancel₀ hw.ne'
    linear_combination G.u 3*hj
  have hh := abs_im_le_norm (conj (X.u 2) * X.u 3)
  rw [hu,abs_neg,abs_mul,abs_of_pos (mul_pos hw (pow_pos (zero_lt_one.trans h.left) 2)),
    norm_mul,norm_conj] at hh
  have ht := le_mul_of_one_le_right hw.le (one_le_pow₀ (n := 2) h.left.le)
  refine (mul_le_mul_of_nonneg_right ht (abs_nonneg (G.u 3))).trans (hh.trans ?_)
  change ‖X.u 2‖*‖X.u 3‖ ≤ ‖X.u 2‖^2 + ‖X.u 3‖^2
  nlinarith [sq_nonneg (‖X.u 2‖-‖X.u 3‖)]

lemma budget (h₂ : 2 ∈ Icc a b) (h₃ : 3 ∈ Icc a b) :
    Budget (fun w => cost e Λ w (incident e Λ a b w)) (Real.pi/2+Real.pi/2) := by
  apply ((h.poisson h₂).add (h.poisson h₃)).mono
  · have hh := h.wave_entire (left_mem_Icc.mpr h.order) (-(a^2)) (right_mem_Icc.mpr h.order)
    have hu := (hh.1.continuous.comp continuous_ofReal).norm.measurable
    have hp := (hh.2.continuous.comp continuous_ofReal).norm.measurable
    have hg := (basis_continuous e Λ 0 1 (by norm_num : (1:ℝ) < 3)).1.abs.measurable
    exact (((measurable_id.pow_const 3).mul hg).div
      ((((measurable_id.pow_const 2).mul_const (b^2)).mul (hu.pow_const 2) |>.add
        ((hp.pow_const 2).div_const (b^2))).add (by fun_prop))).div (by fun_prop)
  intro w hw
  have hd : 0 ≤ incident e Λ a b w := by unfold incident; positivity
  refine ⟨by unfold cost transfer; positivity,?_⟩
  rw [← add_div]
  refine div_le_div_of_nonneg_right (le_trans ?_
    (add_le_add (h.right_mass hw h₂) (h.right_mass hw h₃))) (by positivity)
  rw [← add_div,← mul_add,show w^3*transfer e Λ w = w^2*(w*transfer e Λ w) by ring]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.shell h₂ h₃ hw)
    (sq_nonneg _)) hd

end Segment

lemma left_wave_limit (hΛ : 0 ≤ Λ) {B : ℝ} (z : Scattering e Λ w B) (hw : 0 < w) (hb : 1 < b) :
    Tendsto (fun a => incident e Λ a b w) (𝓝[>] 1)
      (𝓝 (b^2*(z.re.left b+z.im.left b)+2*w^2)) := by
  have he (f g : ℝ) :
      Tendsto (fun a => ‖W (leftWave e Λ a w) (lift (z.re.mix z.im f g)) b‖^2)
      (𝓝[>] 1) (𝓝 ((f^2+g^2)*w^2)) := by
    obtain ⟨hu,hv,hd⟩ := z.inner_form
    have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
    have hh := (ha.pow 4).mul (((hu.const_mul (f^2)).add
      (hd.const_mul (2*f*g))).add (hv.const_mul (g^2)))
    rw [show (1:ℝ)^4*(f^2*w^2+2*f*g*0+g^2*w^2) = (f^2+g^2)*w^2 by ring] at hh
    refine hh.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hb)] with a ha' hab
    let T := z.re.mix z.im f g
    have ht : Segment e Λ a b := ⟨ha',le_of_lt hab,hΛ⟩
    rw [← Mode.mix_left,(ht.waveODE w a (-(a^2))).wronskian (ht.lifted T)
      (right_mem_Icc.mpr ht.order),W]
    obtain ⟨h₁,h₂⟩ := ht.anchor w (left_mem_Icc.mpr ht.order) (-(a^2))
    rw [h₁,h₂,one_mul,← normSq_eq_norm_sq]
    have ha₀ := zero_lt_one.trans ht.left
    simp only [lift,T,Mode.left,Mode.v,normSq_apply,ofReal_re,ofReal_im,
      sub_re,sub_im,mul_re,mul_im,I_re,I_im]
    field_simp
    ring
  have hf := z.flux b hb
  unfold Mode.flux at hf
  have hu : Tendsto (fun a => ‖(leftWave e Λ a w).u b‖^2) (𝓝[>] 1)
      (𝓝 (z.re.u b^2 + z.im.u b^2)) := by
    have hh := he (-(z.im.u b)/w) (z.re.u b/w)
    rw [show ((-(z.im.u b)/w)^2+(z.re.u b/w)^2)*w^2 = z.re.u b^2 + z.im.u b^2 by
      field_simp; ring] at hh
    refine hh.congr fun a => ?_
    let F := z.re.mix z.im (-(z.im.u b)/w) (z.re.u b/w)
    have h₁ : F.u b = 0 := by simp only [F,Mode.mix]; ring
    have h₂ : F.q b = 1 := by simp only [F,Mode.mix]; field_simp; linear_combination hf
    change ‖W _ (lift F) b‖^2 = _
    simp only [W,lift,h₁,h₂,ofReal_zero,ofReal_one,mul_one,mul_zero,sub_zero]
  have hp : Tendsto (fun a => ‖(leftWave e Λ a w).p b‖^2) (𝓝[>] 1)
      (𝓝 (z.re.q b^2 + z.im.q b^2)) := by
    have hh := he (z.im.q b/w) (-(z.re.q b)/w)
    rw [show ((z.im.q b/w)^2+(-(z.re.q b)/w)^2)*w^2 = z.re.q b^2 + z.im.q b^2 by
      field_simp; ring] at hh
    refine hh.congr fun a => ?_
    let F := z.re.mix z.im (z.im.q b/w) (-(z.re.q b)/w)
    have h₁ : F.u b = 1 := by simp only [F,Mode.mix]; field_simp; linear_combination hf
    have h₂ : F.q b = 0 := by simp only [F,Mode.mix]; ring
    change ‖W _ (lift F) b‖^2 = _
    simp only [W,lift,h₁,h₂,ofReal_zero,ofReal_one,mul_one,mul_zero,zero_sub,norm_neg]
  have ha : Tendsto (fun a : ℝ => a) (𝓝[>] 1) (𝓝 1) := nhdsWithin_le_nhds
  have ht := ((hu.const_mul (w^2*b^2)).add (hp.div_const (b^2))).add
    ((ha.pow 2).const_mul (2*w^2))
  have hb' := zero_lt_one.trans hb
  convert ht using 2
  · rfl
  simp only [Mode.left,Mode.v]
  field_simp
  ring


lemma shear (X : Mode e Λ w) (hw : 0 < w) (hb : 1 < b) :
    |b^2*X.left b - X.right b| ≤ (1/w^2+1/w)*X.right b/b := by
  have hb' := zero_lt_one.trans hb
  obtain ⟨hg,hf,hf'⟩ := e.speed_bounds hb
  have hg' : e.g b ≤ 1 := hf.trans (hf'.trans (sub_le_self _ (by positivity)))
  have hi : b^2*X.left b - X.right b =
      ((e.g b)^2*X.y b^2/b - e.g b*(2*X.p b*X.y b))/b := by
    unfold Mode.left Mode.right Mode.v Mode.p Mode.y
    field_simp
    ring
  rw [hi,abs_div,abs_of_pos hb']
  apply div_le_div_of_nonneg_right _ hb'.le
  rw [add_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (by positivity)]
    refine (div_le_self (by positivity) hb.le).trans ?_
    have h₁ := mul_le_of_le_one_left (sq_nonneg (X.y b)) (pow_le_one₀ hg.le hg' (n := 2))
    unfold Mode.right
    refine h₁.trans ?_
    field_simp
    linarith [sq_nonneg (X.p b)]
  · rw [abs_mul,abs_of_pos hg]
    refine (mul_le_of_le_one_left (abs_nonneg _) hg').trans ?_
    rw [abs_le]
    unfold Mode.right
    constructor <;> field_simp <;>
      linarith [sq_nonneg (X.p b+w*X.y b),sq_nonneg (X.p b-w*X.y b)]

lemma right_wave_limit {B : ℝ} (z : Scattering e Λ w B) (hw : 0 < w) :
    Tendsto (fun b => b^2*(z.re.left b+z.im.left b)+2*w^2) atTop (𝓝 (B+2*w^2)) := by
  have ht := (z.infinity.const_mul (1/w^2+1/w)).div_atTop tendsto_id
  have hh : Tendsto (fun b => b^2*(z.re.left b+z.im.left b) -
      (z.re.right b + z.im.right b)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero' (.of_forall fun _ => abs_nonneg _) ?_ ht
    filter_upwards [eventually_gt_atTop (1:ℝ)] with b hb
    simp only [Function.comp_apply,id_eq]
    rw [mul_add,add_sub_add_comm,mul_add (1/w^2+1/w),add_div]
    exact (abs_add_le _ _).trans (add_le_add (shear _ hw hb) (shear _ hw hb))
  simpa only [sub_add_cancel,zero_add] using (hh.add z.infinity).add_const (2*w^2)

def channel (e : Exterior) (Λ w : ℝ) :=
  cost e Λ w (energy e Λ w+2*w^2)

theorem physical_budget (e : Exterior) (hΛ : 0 ≤ Λ) : Budget (channel e Λ) Real.pi := by
  let z (w : ℝ) (hw : 0 < w) := (scattering e Λ hw).some
  let S (w b : ℝ) := if hw : 0 < w then
    b^2*((z w hw).re.left b+(z w hw).im.left b)+2*w^2 else 1
  have first (b : ℝ) (hb : 3 ≤ b) :
      Budget (fun w => cost e Λ w (S w b)) Real.pi := by
    let A (n : ℕ) := 1+1/(n+1:ℝ)
    have ha (n : ℕ) : 1 < A n := by unfold A; exact lt_add_of_pos_right _ (by positivity)
    have hc (n : ℕ) : A n ≤ 2 := by
      have hh : 1/(n+1:ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
      unfold A
      linarith
    have hs (n : ℕ) : Segment e Λ (A n) b := ⟨ha n,by linarith [hc n],hΛ⟩
    have ht (n : ℕ) := (hs n).budget ⟨hc n,by linarith⟩ ⟨by linarith [hc n],hb⟩
    rw [show Real.pi/2+Real.pi/2=Real.pi by ring] at ht
    refine Budget.fatou Real.pi_pos.le ht ?_
    intro w hw
    have hv : Tendsto A atTop (𝓝[>] 1) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_,.of_forall ha⟩
      simpa only [add_zero] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1
    have hu := (left_wave_limit hΛ (z w hw) hw (show 1 < b by linarith)).comp hv
    simp only [S,dite_eq_left hw]
    exact ((tendsto_const_nhds.div hu (by unfold Mode.left; positivity))).div_const _
  let B (n : ℕ) := 3+(n:ℝ)
  have ht := tendsto_atTop_add_const_left _ (3:ℝ) tendsto_natCast_atTop_atTop
  refine Budget.fatou Real.pi_pos.le (fun n => first (B n) (le_add_of_nonneg_right (by positivity))) ?_
  intro w hw
  have hu := (right_wave_limit (z w hw) hw).comp ht
  have hp := (z w hw).lower
  simp only [S,dite_eq_left hw]
  exact ((tendsto_const_nhds.div hu (by nlinarith))).div_const _

end HawkingRadiation.Angular.Green
