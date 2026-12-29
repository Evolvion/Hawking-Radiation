import HawkingRadiation.FreedomIntegrate

/-! # First variations of the rescaling factors -/

open Filter Set Real MeasureTheory
open scoped Topology
noncomputable section

namespace HawkingRadiation.Freedom

open HawkingRadiation.Uniform Transfer

structure Tangent (u f : ℕ → ℝ) : Prop where
  value : Tendsto f atTop (𝓝 1)
  error : Tendsto (fun n => (f n-1)/u n) atTop (𝓝 0)

namespace Tangent

variable {u f g : ℕ → ℝ}

theorem of_error (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n)
    (he : Tendsto (fun n => (f n-1)/u n) atTop (𝓝 0)) : Tangent u f := by
  refine ⟨?_,he⟩
  have ht := (he.mul hu).add_const 1
  rw [zero_mul,zero_add] at ht
  exact ht.congr' (.of_forall fun n => by rw [div_mul_cancel₀ _ (hp n).ne',sub_add_cancel])

theorem square_bound (hu : Tendsto u atTop (𝓝 0)) (hp : ∀ n, 0 < u n) {K : ℝ}
    (he : ∀ᶠ n in atTop, |f n-1| ≤ K*u n^2) : Tangent u f := by
  apply of_error hu hp
  have ht := hu.const_mul K
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards [he] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (hp n),div_le_iff₀ (hp n)]
  linarith only [hn]

theorem mul (h : Tangent u f) (j : Tangent u g) : Tangent u (fun n => f n*g n) := by
  have he := (h.error.mul j.value).add j.error
  rw [zero_mul,zero_add] at he
  refine ⟨by simpa only [one_mul] using h.value.mul j.value,he.congr' ?_⟩
  filter_upwards with n
  ring

theorem div (h : Tangent u f) (j : Tangent u g) : Tangent u (fun n => f n/g n) := by
  have he := (h.error.sub j.error).div j.value one_ne_zero
  rw [sub_zero,zero_div] at he
  refine ⟨by simpa only [div_one] using! h.value.div j.value one_ne_zero,he.congr' ?_⟩
  filter_upwards [j.value.eventually_ne one_ne_zero] with n hn
  rw [Pi.div_apply,show f n/g n-1 = (f n-g n)/g n by field_simp]
  ring

theorem fourth (h : Tangent u f) : Tangent u (fun n => f n ^ 4) := by
  simpa only [show ∀ x : ℝ, x*x*(x*x) = x^4 from fun x => by ring] using
    (h.mul h).mul (h.mul h)

theorem slope {c : ℝ} (h : Tangent u f)
    (hg : Tendsto (fun n => (g n-1)/u n) atTop (𝓝 c)) :
    Tendsto (fun n => (f n*g n-1)/u n) atTop (𝓝 c) := by
  have he := (h.value.mul hg).add h.error
  rw [one_mul,add_zero] at he
  refine he.congr' ?_
  filter_upwards with n
  ring

end Tangent

end HawkingRadiation.Freedom
