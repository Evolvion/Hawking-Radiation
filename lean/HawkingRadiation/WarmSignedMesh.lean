import HawkingRadiation.WarmRealPanel

/-! The inverse-radius mesh with a rational upper approximation to π.
All finite panels and the infinite continuation use the same scale. -/
noncomputable section
namespace HawkingRadiation.Uniform.Warm
open Real Set
open Stair (radius radius_gt radius_step profile_monotone)

def temp (a : ℕ) := (a:ℝ)/10000000
def base (a : ℕ) := (a:ℝ)/125663708

def top (a n i : ℕ) : ℕ :=
  if 4*i ≤ 3*n then 80000000*i^2+8*a*i*(n-i)+a*(3*i-n)^2
  else 320000000*n-(560000000-49*a)*(n-i)

def bot (n i : ℕ) : ℕ :=
  if 4*i ≤ 3*n then 80000000*n^2 else 320000000*n

def slow (a n i : ℕ) := base a / ((top a n i : ℝ)/bot n i)

def thickness (a n i : ℕ) (σ : ℝ) :=
  2*σ*slow a n i*n/((↑(n-i):ℝ)*((↑(n-i):ℝ)+1))

def sweep (a n : ℕ) (σ : ℝ) : ℕ → Pair
  | 0 => (1,0)
  | j+1 => update (↑(n-(j+1))) (thickness a n (j+1) σ) (sweep a n σ j)

def amp (a n : ℕ) (σ : ℝ) :=
  let u := sweep a n σ (n-1)
  u.1 + (u.1+u.2)/(2*σ*base a*n)

variable {a n i : ℕ} {σ : ℝ}

lemma base_pos (ha : 0 < a) : 0 < base a := by unfold base; positivity

lemma base_le (a : ℕ) : base a ≤ temp a/(4*π) := by
  unfold base temp
  rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
  have hp := mul_le_mul_of_nonneg_left (pi_lt_d20.le) (Nat.cast_nonneg (α := ℝ) a)
  linarith

lemma mesh_speed (ha : temp a ∈ Ioc (0:ℝ) 1) (hi : 0 < i) (hn : i < n) :
    profile (temp a) (radius n i) ≤ (top a n i : ℝ)/bot n i := by
  have hn' : 0 < n := hi.trans hn
  have hp : (i:ℝ) < n := by exact_mod_cast hn
  have hd := sub_pos.mpr hp
  have hm : 1-1/radius n i = (i:ℝ)/n := by unfold radius; field_simp; ring
  unfold profile
  simp only [hm]
  apply le_trans (min_le_right _ _)
  have he : radius n i ≤ 4 ↔ 4*i ≤ 3*n := by
    rw [radius,div_le_iff₀ hd]
    constructor
    · intro h
      have hh : 4*(i:ℝ) ≤ 3*n := by linarith
      exact_mod_cast hh
    · intro h
      have hh : 4*(i:ℝ) ≤ 3*n := by exact_mod_cast h
      linarith
  simp only [he,top,bot]
  split
  · have hh : max (3*(i/n:ℝ)-1) 0 = (↑(3*i-n):ℝ)/n := by
      rcases le_total n (3*i) with h|h
      · have hh : (n:ℝ) ≤ 3*i := by exact_mod_cast h
        rw [Nat.cast_sub h,max_eq_left (by field_simp; linarith)]
        push_cast
        field_simp
      · have hh : 3*(i:ℝ) ≤ n := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h,Nat.cast_zero,zero_div,max_eq_right (by field_simp; linarith)]
    rw [hh]
    unfold temp
    push_cast [Nat.cast_sub hn.le]
    field_simp
    linarith
  · rename_i h
    have hu : a ≤ 10000000 := by
      have ht := ha.2
      unfold temp at ht
      exact_mod_cast (div_le_one (by norm_num)).mp ht
    have hu' : 49*a ≤ 560000000 := by omega
    have hb : (560000000-49*a)*(n-i) ≤ 320000000*n := by
      exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by omega)
    rw [Nat.cast_sub hb,Nat.cast_mul (560000000-49*a),Nat.cast_sub hu',Nat.cast_sub hn.le]
    unfold temp radius
    push_cast
    field_simp
    linarith

lemma bot_pos (hn : 0 < n) (i : ℕ) : 0 < bot n i := by
  unfold bot
  split <;> positivity

lemma top_pos (ha : temp a ∈ Ioc (0:ℝ) 1) (hi : 0 < i) (hn : i < n) :
    0 < top a n i := by
  have he := (profile_pos ha.1 (radius_gt hi hn)).trans_le (mesh_speed ha hi hn)
  have hb : (0:ℝ) < bot n i := by exact_mod_cast bot_pos (hi.trans hn) i
  rw [lt_div_iff₀ hb,zero_mul] at he
  exact_mod_cast he

lemma slow_pos (ha : temp a ∈ Ioc (0:ℝ) 1) (hi : 0 < i) (hn : i < n) :
    0 < slow a n i := by
  have hp : 0 < a := by
    have := ha.1
    simpa [temp] using this
  exact div_pos (base_pos hp)
    ((profile_pos ha.1 (radius_gt hi hn)).trans_le (mesh_speed ha hi hn))

lemma thickness_pos (ha : temp a ∈ Ioc (0:ℝ) 1) (hi : 0 < i)
    (hn : i < n) (hs : 0 < σ) : 0 < thickness a n i σ := by
  have := slow_pos ha hi hn
  have := Nat.sub_pos_of_lt hn
  have := hi.trans hn
  unfold thickness
  positivity

lemma sweep_pos (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : i < n) (hs : 0 < σ) :
    1 ≤ (sweep a n σ i).1 ∧ 0 ≤ (sweep a n σ i).2 := by
  induction i with
  | zero => simp [sweep]
  | succ i ih =>
    rw [sweep]
    exact update_pos (by exact_mod_cast Nat.sub_pos_of_lt hn)
      (thickness_pos ha (by omega) hn hs) (ih (by omega))

def transfer (a n : ℕ) : ℕ → ℝ → Stair.State
  | 0 => fun _ => (1,0)
  | j+1 => fun σ => step (slow a n (j+1)) (radius n j) (radius n (j+1)) σ
      (transfer a n j σ)

lemma transfer_sweep (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : i < n) (hs : 0 < σ) :
    transfer a n i σ = embed (sweep a n σ i) := by
  induction i with
  | zero => simp [transfer,sweep,embed]
  | succ i ih =>
    have hv := slow_pos ha (by omega) hn
    have hm : 0 < (↑(n-(i+1)):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hr : radius n (i+1) = n/(↑(n-(i+1)):ℝ) := by rw [radius,Nat.cast_sub hn.le]
    have hl : radius n i = n/((↑(n-(i+1)):ℝ)+1) := by
      rw [radius,Nat.cast_sub hn.le]
      push_cast
      ring_nf
    simp only [transfer,sweep,hl,hr,ih (by omega), step_update hn' hm hv hs]
    rfl

lemma sweep_plan (ha : temp a ∈ Ioc (0:ℝ) 1) (hi : 0 < i) (hn : i < n) :
    Plan (temp a) (radius n i) (transfer a n i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hv := slow_pos ha hi hn
    have hh {l : ℝ} (hl : 1 ≤ l) (t : ℝ) (ht : t ∈ Ioo l (radius n (i+1))) :
        slow a n (i+1) ≤ density (temp a) t := by
      have hx := profile_pos ha.1 (hl.trans_lt ht.1)
      exact div_le_div₀ (by have := ha.1; positivity) (base_le a) hx
        ((profile_monotone ha (hl.trans ht.1.le) (radius_gt hi hn).le ht.2.le).trans
          (mesh_speed ha hi hn))
    rw [transfer]
    cases i with
    | zero =>
      rw [Stair.radius_zero (by omega)]
      exact .first (radius_gt hi hn) hv (hh le_rfl)
    | succ i =>
      exact .next (ih (by omega) (by omega)) (radius_step hn) hv
        (hh (radius_gt (by omega) (by omega)).le)

lemma amp_pos (ha : temp a ∈ Ioc (0:ℝ) 1) (hn : 2 ≤ n) (hs : 0 < σ) :
    0 < amp a n σ := by
  obtain ⟨hl,hr⟩ := sweep_pos ha (show n-1 < n by omega) hs
  have hb : 0 < a := by simpa [temp] using ha.1
  have hp := base_pos hb
  have hh := zero_lt_one.trans_le hl
  have hx : 0 < n := by omega
  unfold amp
  dsimp only
  positivity

private lemma linear_congr {f g : ℝ → ℝ} (h : ∀ σ > 0, f σ = g σ)
    {l : Poles} (hl : valid l) : linear f l = linear g l := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨σ,q⟩
    have hs : 0 < (σ:ℝ) := by exact_mod_cast (show 0 < σ from hl _ List.mem_cons_self)
    simp only [linear,h _ hs,ih (fun u hu => hl _ (List.mem_cons_of_mem _ hu))]

theorem signed_mesh {e : Exterior} {y : ℝ} (ha : 0 < a) (hn : 2 ≤ n)
    (hτ : e.τ ∈ Icc (temp a) y)
    (hgap : W 7.5*y/8 < threshold 7.5 (y/(4*π)) -
      π * charge (fun σ => σ*log (amp a n σ))) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) := by
  have ht : temp a ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold temp; positivity,hτ.1.trans e.temperature.2⟩
  have hi : n-1 < n := by omega
  have h := sweep_plan ht (show 0 < n-1 by omega) hi
  apply h.signed (base_pos ha) (base_le a) ht.1 hτ
  have hr : radius n (n-1) = n := by
    rw [radius,Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    rw [sub_sub_cancel,div_one]
  have he (σ : ℝ) (hs : 0 < σ) :
      outgoing (base a) (radius n (n-1)) σ (transfer a n (n-1) σ) =
      (amp a n σ : ℂ) := by
    rw [transfer_sweep ht hi hs,hr]
    simp [outgoing,amp,embed]
  have hh (σ : ℝ) (hs : 0 < σ) :
      σ*log ‖outgoing (base a) (radius n (n-1)) σ (transfer a n (n-1) σ)‖ =
      σ*log (amp a n σ) := by
    rw [he _ hs,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (amp_pos ht hn hs)]
  unfold bill charge
  rw [linear_congr hh poles_valid]
  exact hgap

end HawkingRadiation.Uniform.Warm
