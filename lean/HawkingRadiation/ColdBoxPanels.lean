import HawkingRadiation.ColdBoxCeiling
import HawkingRadiation.ColdBoxSignedLimit
import HawkingRadiation.WarmRealPanel

/-! # Exact positive products for cold dip profiles -/
open Set Real
noncomputable section
namespace HawkingRadiation.Uniform.ColdBox
open Warm Transfer
open Stair (State)

def flow (m : ℕ) (ds : List Test) : ℕ → ℝ → State
  | 0, _ => (1,0)
  | j+1, k => step (1/read (ceiling m j ds)) (rad m j) (rad m (j+1)) k (flow m ds j k)

def thick (m : ℕ) (ds : List Test) (j : ℕ) (k : ℝ) :=
  2*k*(1/read (ceiling m j ds))*rad m j/m

def sweep (m : ℕ) (ds : List Test) : ℕ → ℝ → Pair
  | 0, _ => (1,0)
  | j+1, k => update m (thick m ds j k) (sweep m ds j k)

def amp (m : ℕ) (ds : List Test) (n : ℕ) (k : ℝ) :=
  let u := sweep m ds n k
  u.1+(u.1+u.2)/(2*k*rad m n)

variable {m n j : ℕ} {ds : List Test} {e : Exterior} {k s : ℝ}

structure Profile (e : Exterior) (m : ℕ) (ds : List Test) : Prop where
  start : horizonScale e < 0.0088
  mesh : 0 < m
  dips : hits (thermal e (horizonScale e)) (horizonScale e) ds

namespace Profile
variable (h : Profile e m ds)
include h

lemma pos (j : ℕ) : 0 < read (ceiling m j ds) := by
  obtain ⟨r,hr,hr'⟩ := exists_between (rad_step h.mesh j)
  exact ((thermal_speed e (horizonScale_pos e)).pos
    ((h.start.trans_le (rad_lower h.mesh j)).trans hr)).trans_le
    (h.dips.ceiling (horizonScale_pos e) h.start h.mesh ⟨hr,hr'⟩)

lemma level (j : ℕ) : 0 < ceiling m j ds := by
  simpa [read,scale] using h.pos j

theorem cascade (n : ℕ) :
    Cascade (fun r => 1/thermal e (horizonScale e) r) 0.0088 (rad m n) (flow m ds n) := by
  induction n with
  | zero =>
    rw [rad_zero]
    exact .start
  | succ j ih =>
    refine .next ih (rad_step h.mesh j) (one_div_pos.mpr (h.pos j)) ?_
    intro r hr
    exact one_div_le_one_div_of_le ((thermal_speed e (horizonScale_pos e)).pos
      ((h.start.trans_le (rad_lower h.mesh j)).trans hr.1))
      (h.dips.ceiling (horizonScale_pos e) h.start h.mesh hr)

lemma sweep_eq (hk : 0 < k) (n : ℕ) : flow m ds n k = embed (sweep m ds n k) ∧
    1 ≤ (sweep m ds n k).1 ∧ 0 ≤ (sweep m ds n k).2 := by
  have hm := h.mesh
  induction n with
  | zero => simp [flow,sweep,embed]
  | succ j ih =>
    have hv := one_div_pos.mpr (h.pos j)
    have hr := rad_pos hm j
    have hm' : (0:ℝ) < m := by exact_mod_cast hm
    have hh := step_update (mul_pos hr (add_pos hm' zero_lt_one)) hm' hv hk (sweep m ds j k)
    rw [mul_div_cancel_right₀ _ (by positivity),← rad_succ hm,
      show 2*k*(1/read (ceiling m j ds))*(rad m j*(m+1))/(m*(m+1)) =
        thick m ds j k by unfold thick; field_simp] at hh
    rw [flow,sweep,ih.1,hh]
    exact ⟨rfl,update_pos hm' (by unfold thick; positivity) ih.2⟩

lemma amp_pos (n : ℕ) (hk : 0 < k) : 0 < amp m ds n k := by
  have hh := (h.sweep_eq hk n).2
  have := zero_lt_one.trans_le hh.1
  have := hh.2
  have := rad_pos h.mesh n
  dsimp only [amp]
  positivity

lemma signed (n : ℕ) (hs : 0 < s) (hgap : W (7.5*s)*e.τ/8 < threshold (7.5*s) 0.0088 -
    π * charge (fun σ => s*σ * log (amp m ds n (s*σ)))) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  apply (h.cascade n).signed h.start hs
  have he (σ : ℝ) (hσ : 0 < σ) :
      outgoing 1 (rad m n) σ (flow m ds n σ) = (amp m ds n σ:ℂ) := by
    rw [(h.sweep_eq hσ n).1]
    simp [outgoing,embed,amp]
  have hh (σ : ℝ) (hσ : 0 < σ) :
      s*σ * log ‖outgoing 1 (rad m n) (s*σ) (flow m ds n (s*σ))‖ =
      s*σ * log (amp m ds n (s*σ)) := by
    rw [he _ (mul_pos hs hσ),Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (h.amp_pos n (mul_pos hs hσ))]
  have hl {f g : ℝ → ℝ} (he : ∀ σ > 0, f σ = g σ) {l : Poles} (hl : valid l) :
      linear f l = linear g l := by
    induction l with
    | nil => rfl
    | cons p l ih =>
      rcases p with ⟨σ,q⟩
      have hσ : 0 < (σ:ℝ) := by exact_mod_cast (show 0 < σ from hl _ List.mem_cons_self)
      simp only [linear,he _ hσ,ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))]
  unfold bill charge
  dsimp only
  rw [hl hh poles_valid]
  exact hgap

end Profile
end HawkingRadiation.Uniform.ColdBox
