import HawkingRadiation.ColdBoxGeometry
import HawkingRadiation.ColdWallWitness

/-!
# Backward propagation through a short subwall

A real wave gives a covector (F,B) = (r²v,−r²u). For nonnegative terminal
data (p,m), the two coordinate rows give F(r) ≥ −m D(a−r), where D bounds
the phase rate and D(a−b) ≤ 1. This suffices for a lower bound on B, hence
on the energy lost in propagation from a back to b.
-/

open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdWall
open Transfer

namespace Rows

variable {g : ℝ → ℝ} {a b k t D r p m : ℝ}

structure Slab (g : ℝ → ℝ) (t a k b D : ℝ) : Prop where
  speed : Speed g t
  start : 0 < t
  freq : 0 < k
  inner : t < b
  order : b ≤ a
  rate : 0 ≤ D
  phase : D*(a-b) ≤ 1
  bound : ∀ r ∈ Icc b a, k/g r ≤ D

variable (w : Wave g k (Ioi t))

def F (r : ℝ) : ℝ := r^2*w.v r
def B (r : ℝ) : ℝ := -(r^2*w.u r)
def E (r : ℝ) : ℝ := F w r ^ 2 + B w r ^ 2

theorem dF (hr : t < r) : HasDerivAt (F w) (k/g r*B w r) r := by
  refine (w.dflux hr).congr_deriv ?_
  unfold B
  ring

theorem E_eq (r : ℝ) : E w r = r^4*w.energy r := by
  unfold E F B Wave.energy
  ring

theorem dE (hr : t < r) (hr₀ : 0 < r) : HasDerivAt (E w) (4*B w r^2/r) r := by
  rw [show E w = fun x => x^4*w.energy x by funext x; exact E_eq w x]
  refine (((hasDerivAt_id' r).fun_pow 4).fun_mul (w.denergy hr hr₀)).congr_deriv ?_
  simp only [Nat.cast_ofNat,Nat.reduceSub,B,Wave.energy]
  field_simp
  ring

theorem E_mono (ht : 0 < t) : MonotoneOn (E w) (Ioi t) := by
  apply mono_of_deriv (convex_Ioi _)
  intro x hx
  have hp := ht.trans hx
  exact ⟨_, dE w hx hp, by positivity⟩

theorem F_bound (h : Slab g t a k b D) (he : E w a = 1) (hr : r ∈ Icc b a) :
    F w a - D*(a-r) ≤ F w r := by
  have hm : AntitoneOn (fun s => F w s - D*s) (Icc b a) := by
    apply anti_of_deriv (convex_Icc _ _)
    intro s hs
    have hu := h.inner.trans_le hs.1
    have hh := E_mono w h.start hu (hu.trans_le hs.2) hs.2
    rw [he, E] at hh
    have hb : B w s ≤ 1 := by nlinarith [sq_nonneg (F w s)]
    refine ⟨_, (dF w hu).fun_sub ((hasDerivAt_id' s).const_mul D), ?_⟩
    rw [mul_one, sub_nonpos]
    exact (mul_le_of_le_one_right (div_nonneg h.freq.le (h.speed.pos hu).le) hb).trans (h.bound s hs)
  have hh := hm hr (right_mem_Icc.mpr h.order) hr.2
  dsimp only at hh
  linarith only [hh]

theorem basis (h : Slab g t a k b D) (p m : ℝ) :
    ∃ v : Wave g k (Ioi t), F v a = p ∧ B v a = m := by
  have ha := (h.start.trans h.inner).trans_le h.order
  obtain ⟨v,h₁,h₂⟩ := real_wave h.speed (h.inner.trans_le h.order) k (-m/a^2) (p/a^2)
  refine ⟨v, ?_, ?_⟩
  · rw [F,h₂,mul_div_cancel₀ _ (sq_pos_of_pos ha).ne']
  · rw [B,h₁,mul_div_cancel₀ _ (sq_pos_of_pos ha).ne',neg_neg]

/-- Only the first coordinate needs control before integrating the flux. -/
theorem row (h : Slab g t a k b D) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    ∃ v : Wave g k (Ioi t), F v a = p ∧ B v a = m ∧
      ∀ r ∈ Icc b a, -(m*D*(a-r)) ≤ F v r := by
  obtain ⟨u,hu,hu'⟩ := basis h 1 0
  obtain ⟨v,hv,hv'⟩ := basis h 0 1
  have he (r : ℝ) : F (u.combine v p m) r = p * F u r + m * F v r := by
    unfold F Wave.combine; ring
  refine ⟨u.combine v p m, by rw [he,hu,hv]; ring, ?_, ?_⟩
  · rw [show B (u.combine v p m) a = p * B u a + m * B v a by unfold B Wave.combine; ring,
      hu', hv']
    ring
  intro r hr
  have h₁ := F_bound u h (by norm_num [E,hu,hu']) hr
  have h₂ := F_bound v h (by norm_num [E,hv,hv']) hr
  rw [hu] at h₁
  rw [hv] at h₂
  have h₀ : 0 ≤ F u r := sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_left (sub_le_sub_left hr.1 a) h.rate).trans h.phase) |>.trans h₁
  rw [he]
  linarith only [mul_nonneg hp h₀, mul_le_mul_of_nonneg_left h₂ hm]

theorem B_bound (h : Slab g t a k b D) (hm : 0 ≤ m) (hw : B w a = m)
    (hf : ∀ s ∈ Icc b a, -(m*D*(a-s)) ≤ F w s) (hr : r ∈ Icc b a) :
    m*((r/a)^2 - (D*(a-r))^2/2) ≤ B w r := by
  have ha := (h.start.trans h.inner).trans_le h.order
  have hu : AntitoneOn (fun s => -w.u s + m/2*(D*(a-s))^2/s^2) (Icc b a) := by
    apply anti_of_deriv (convex_Icc _ _)
    intro s hs
    have hh := h.inner.trans_le hs.1
    have hs₀ := h.start.trans hh
    have hv : 0 ≤ m*D*(a-s) := mul_nonneg (mul_nonneg hm h.rate) (sub_nonneg.mpr hs.2)
    have h₁ : -(m*D^2*(a-s)) ≤ k/g s * F w s := by
      have hh₁ := mul_le_mul_of_nonneg_right (h.bound s hs) hv
      have hh₂ := mul_le_mul_of_nonneg_left (hf s hs) (div_nonneg h.freq.le (h.speed.pos hh).le)
      linarith only [hh₁,hh₂]
    have h₂ : -(k*w.v s/g s) ≤ m*D^2*(a-s)/s^2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hs₀)]
      unfold F at h₁
      simp only [div_eq_mul_inv] at h₁ ⊢
      linarith only [h₁]
    have hd := hasDerivAt_id' s
    refine ⟨_, (w.du hh).neg.fun_add (((((hd.const_sub a).const_mul D).fun_pow 2).const_mul
      (m/2)).fun_div (hd.fun_pow 2) (sq_pos_of_pos hs₀).ne'), ?_⟩
    simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
    refine le_trans (add_le_add_left h₂ _) ?_
    field_simp
    linarith only [mul_nonneg hm (sq_nonneg (D*(a-s)))]
  have he := hu hr (right_mem_Icc.mpr h.order) hr.2
  dsimp only at he
  rw [sub_self,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_div,add_zero] at he
  have hr₀ := (h.start.trans h.inner).trans_le hr.1
  have hs : -w.u a = m/a^2 := by rw [← hw,B]; field_simp
  rw [hs] at he
  unfold B
  field_simp at he ⊢
  linarith only [he]

private theorem derivative_bound (h : Slab g t a k b D) (hm : 0 ≤ m) (hr : r ∈ Icc b a)
    (hb : m*((r/a)^2 - (D*(a-r))^2/2) ≤ B w r) :
    4*m^2*(r^3/a^4 - D^2*(a-b)*(a-r)/a) ≤ 4*B w r^2/r := by
  have hr₀ := (h.start.trans h.inner).trans_le hr.1
  have ha := hr₀.trans_le hr.2
  have hs : m^2*((r/a)^4 - (r/a)^2*(D*(a-r))^2) ≤ B w r^2 := by
    linarith only [sq_nonneg (B w r - m*(r/a)^2),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ m*(r/a)^2 by positivity)]
  have hu : r*(a-r) ≤ a*(a-b) :=
    mul_le_mul hr.2 (sub_le_sub_left hr.1 _) (sub_nonneg.mpr hr.2) ha.le
  have ht := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ m^2*r*D^2*(a-r)/a^2 from
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hr.2)) (sq_nonneg _))
  rw [le_div_iff₀ hr₀]
  field_simp at ht hs ⊢
  linarith only [hs,mul_le_mul_of_nonneg_right ht (show 0 ≤ r*a^2 by positivity)]

def envelope (a b D : ℝ) : ℝ := (b/a)^4 + 2*D^2*(a-b)^3/a

private def correction (a b D m r : ℝ) : ℝ := m^2*((r/a)^4 + 2*D^2*(a-b)*(a-r)^2/a)

theorem E_bound (h : Slab g t a k b D) (hm : 0 ≤ m) (hw : B w a = m)
    (hf : ∀ s ∈ Icc b a, -(m*D*(a-s)) ≤ F w s) :
    E w b ≤ F w a^2 + envelope a b D * m^2 := by
  have ha := (h.start.trans h.inner).trans_le h.order
  have hu : MonotoneOn (fun s => E w s - correction a b D m s) (Icc b a) := by
    apply mono_of_deriv (convex_Icc _ _)
    intro s hs
    have hh := h.inner.trans_le hs.1
    have hd := hasDerivAt_id' s
    have hc : HasDerivAt (correction a b D m) (4*m^2*(s^3/a^4-D^2*(a-b)*(a-s)/a)) s := by
      refine ((((hd.div_const a).fun_pow 4).fun_add
        ((((hd.const_sub a).fun_pow 2).const_mul (2*D^2*(a-b))).div_const a)).const_mul
        (m^2)).congr_deriv ?_
      simp only [Nat.cast_ofNat,Nat.reduceSub,pow_one]
      field_simp
      ring
    exact ⟨_, (dE w hh (h.start.trans hh)).fun_sub hc,
      sub_nonneg.mpr (derivative_bound w h hm hs (B_bound w h hm hw hf hs))⟩
  have he := hu (left_mem_Icc.mpr h.order) (right_mem_Icc.mpr h.order) h.order
  dsimp only at he
  rw [show E w a = F w a^2+m^2 by rw [E,hw],
    show correction a b D m a = m^2 by simp [correction,ha.ne'],
    show correction a b D m b = envelope a b D * m^2 by unfold correction envelope; ring] at he
  linarith only [he]

variable {Z : Solution g k (Ioi t)}

def evalSq (Z : Solution g k (Ioi t)) (a p m : ℝ) :=
  (p * (Z.field a).re + m * (Z.velocity a).re)^2 +
    (p * (Z.field a).im + m * (Z.velocity a).im)^2

/-- At the subwall the remaining backward transfer is contractive. -/
theorem subwall (h : Slab g t a k b D) (hi : Incoming Z) (hp : 0 ≤ p) (hm : 0 ≤ m) :
    evalSq Z a p m ≤ p^2 + envelope a b D * m^2 := by
  obtain ⟨v,hF,hB,hv⟩ := row h hp hm
  have he := E_bound v h hm hB hv
  rw [hF] at he
  have h₀ (u : Wave g k (Ioi t)) (x : ℝ) :
      F v x * u.u x + B v x * u.v x = u.wronskian v x := by
    unfold F B Wave.wronskian; ring
  have h₁ (u : Wave g k (Ioi t)) :
      F v b * u.u b + B v b * u.v b = p * u.u a + m * u.v a := by
    rw [h₀, u.wronskian_eq _ (convex_Ioi t) (Ioi_subset_Ioi h.start.le) h.inner
      (h.inner.trans_le h.order), ← h₀, hF, hB]
  have hc := (hi.contracts h.start h.inner).dual (F v b) (B v b)
  simp only [Solution.field,Solution.velocity,h₁] at hc
  exact hc.trans he

end Rows

end HawkingRadiation.Uniform.ColdWall
