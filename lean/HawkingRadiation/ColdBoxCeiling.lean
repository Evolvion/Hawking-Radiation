import HawkingRadiation.ColdBoxGeometry

/-! # Integer ceilings on a geometric radial mesh
Radii and speeds are in millionths. A dip records the bracketing
radii and a lower bound for the deficit. -/
noncomputable section
namespace HawkingRadiation.Uniform.ColdBox
open Set Transfer

abbrev Test := ℕ × ℕ × ℕ
abbrev scale : ℕ := 1000000
def read (n : ℕ) := (n:ℝ)/scale
def hit (g : ℝ → ℝ) (t : ℝ) (d : Test) := Dip g t (read d.1) (read d.2.1) (read d.2.2)
def hits (g : ℝ → ℝ) (t : ℝ) (ds : List Test) := ∀ d ∈ ds, hit g t d

def top (m j : ℕ) := 8800*(m+1)^j
def bot (m j : ℕ) := m^j
def rad (m j : ℕ) := (top m j : ℝ)/(scale*bot m j)

def inner (x y D : ℕ) :=
  if y ≤ x then 0 else
    min (Nat.sqrt (scale^2-scale*D*x^2/y^2)+1)
        (scale-3*D*x^2*y/(4*y^3+2*x^3))

def outer (x y D : ℕ) := if x ≤ y then 0 else scale-D*y/x

def cap (m j : ℕ) (d : Test) :=
  max (inner (top m j) (d.2.1*bot m j) d.2.2)
      (outer (top m (j+1)) (d.1*bot m (j+1)) d.2.2)

def ceiling (m j : ℕ) : List Test → ℕ
  | [] => scale
  | d::ds => min (cap m j d) (ceiling m j ds)

variable {m j : ℕ} {d : Test} {e : Exterior} {t R : ℝ}

lemma unit_pos : 0 < (scale:ℝ) := by norm_num [scale]
lemma read_nn (n : ℕ) : 0 ≤ read n := by unfold read; positivity
lemma read_mono {a b : ℕ} (h : a ≤ b) : read a ≤ read b := by unfold read; gcongr

lemma bot_pos (hm : 0 < m) (j : ℕ) : 0 < bot m j := pow_pos hm j
lemma top_pos (m j : ℕ) : 0 < top m j := by unfold top; positivity
lemma rad_pos (hm : 0 < m) (j : ℕ) : 0 < rad m j := by
  have := bot_pos hm j
  have := top_pos m j
  unfold rad
  positivity

lemma rad_zero (m : ℕ) : rad m 0 = 0.0088 := by norm_num [rad,top,bot,scale]
lemma rad_succ (hm : 0 < m) (j : ℕ) :
    rad m (j+1) = rad m j * (m+1)/m := by
  unfold rad top bot
  push_cast
  rw [pow_succ,pow_succ]
  field_simp

lemma rad_step (hm : 0 < m) (j : ℕ) : rad m j < rad m (j+1) := by
  rw [rad_succ hm,lt_div_iff₀ (by positivity)]
  linarith [rad_pos hm j]

lemma rad_lower (hm : 0 < m) (j : ℕ) : 0.0088 ≤ rad m j :=
  (rad_zero m).symm.trans_le ((strictMono_nat_of_lt_succ (rad_step hm)).monotone (Nat.zero_le j))

private lemma floor_bound (a b c : ℕ) :
    (c:ℝ)*b ≤ ((c-a/b:ℕ):ℝ)*b+a := by
  have hh : c*b ≤ (c-a/b)*b+a := by
    refine le_trans (Nat.mul_le_mul_right _ (show c ≤ c-a/b+a/b by omega)) ?_
    rw [add_mul]
    exact Nat.add_le_add_left (Nat.div_mul_le_self _ _) _
  exact_mod_cast hh

private lemma sqrt_bound (a b c : ℕ) :
    (c:ℝ)*b ≤ ((Nat.sqrt (c-a/b)+1:ℕ):ℝ)^2*b+a := by
  have hh := Nat.lt_succ_sqrt' (c-a/b)
  have he := floor_bound a b c
  have hu : ((c-a/b:ℕ):ℝ) ≤ ((Nat.sqrt (c-a/b)+1:ℕ):ℝ)^2 := by exact_mod_cast hh.le
  exact he.trans (by gcongr)

private lemma inner_cover_nat (x y D : ℕ) :
    y ≤ x ∨
    ((scale:ℝ)^2-(inner x y D:ℝ)^2)*y^2 ≤ (scale:ℝ)*D*x^2 ∨
    ((scale:ℝ)-inner x y D)*(4*y^3+2*x^3) ≤ (3:ℝ)*D*x^2*y := by
  by_cases h : y ≤ x
  · exact .inl h
  rw [inner,ite_eq_right h]
  right
  rcases min_choice (Nat.sqrt (scale^2-scale*D*x^2/y^2)+1)
    (scale-3*D*x^2*y/(4*y^3+2*x^3)) with he|he
  · left
    rw [he,sub_mul,sub_le_iff_le_add']
    have hh := sqrt_bound (scale*D*x^2) (y^2) (scale^2)
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow] at hh ⊢
    exact hh
  · right
    rw [he,sub_mul,sub_le_iff_le_add']
    have hh := floor_bound (3*D*x^2*y) (4*y^3+2*x^3) scale
    push_cast only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add,Nat.cast_pow] at hh
    exact hh

private lemma outer_cover_nat (x y D : ℕ) :
    x ≤ y ∨ ((scale:ℝ)-outer x y D)*x ≤ (D:ℝ)*y := by
  by_cases h : x ≤ y
  · exact .inl h
  right
  rw [outer,ite_eq_right h,sub_mul,sub_le_iff_le_add']
  have hh := floor_bound (D*y) x scale
  rw [Nat.cast_mul] at hh
  exact hh

private lemma cap_cover (hm : 0 < m) (j : ℕ) (d : Test) :
    Covers (read d.1) (read d.2.1) (read d.2.2)
      (rad m j) (rad m (j+1)) (read (cap m j d)) := by
  obtain ⟨L,H,D⟩ := d
  let i := inner (top m j) (H*bot m j) D
  let o := outer (top m (j+1)) (L*bot m (j+1)) D
  have hi : (i:ℝ) ≤ cap m j (L,H,D) := by exact_mod_cast (le_max_left i o)
  have ho : (o:ℝ) ≤ cap m j (L,H,D) := by exact_mod_cast (le_max_right i o)
  have hb := bot_pos hm j
  have hb' := bot_pos hm (j+1)
  have hS := unit_pos
  constructor
  · rcases inner_cover_nat (top m j) (H*bot m j) D with h|h|h
    · left
      simp only [rad,read]
      field_simp
      exact_mod_cast h
    · right; left
      have hh := (mul_le_mul_of_nonneg_right
        (sub_le_sub_left (pow_le_pow_left₀ (by positivity) hi 2) ((scale:ℝ)^2))
        (sq_nonneg (↑(H*bot m j):ℝ))).trans h
      rw [Nat.cast_mul] at hh
      simp only [rad,read]
      field_simp
      linarith only [hh]
    · right; right
      have hh := (mul_le_mul_of_nonneg_right (sub_le_sub_left hi (scale:ℝ))
        (show 0 ≤ 4*(↑(H*bot m j):ℝ)^3+2*(↑(top m j):ℝ)^3 by positivity)).trans h
      rw [Nat.cast_mul] at hh
      simp only [rad,read]
      field_simp
      linarith only [hh]
  · rcases outer_cover_nat (top m (j+1)) (L*bot m (j+1)) D with h|h
    · left
      simp only [rad,read]
      field_simp
      rw [mul_comm] at h
      exact_mod_cast h
    · right
      have hh := (mul_le_mul_of_nonneg_right (sub_le_sub_left ho (scale:ℝ))
        (Nat.cast_nonneg (α := ℝ) (top m (j+1)))).trans h
      rw [Nat.cast_mul] at hh
      simp only [rad,read]
      field_simp
      linarith only [hh]

theorem hits.ceiling {ds : List Test} (h : hits (thermal e t) t ds)
    (ht : 0 < t) (ha : t < 0.0088) (hm : 0 < m)
    (hR : R ∈ Ioo (rad m j) (rad m (j+1))) :
    thermal e t R ≤ read (ceiling m j ds) := by
  have hl := ha.trans_le (rad_lower hm j)
  induction ds with
  | nil =>
    rw [ColdBox.ceiling,read,div_self unit_pos.ne']
    exact (thermal_speed e ht).le (hl.trans hR.1)
  | cons d ds ih =>
    have he := Dip.bound ht hl (h d List.mem_cons_self) (read_nn _) (cap_cover hm j d) hR
    have hu := ih (fun p hp => h p (List.mem_cons_of_mem _ hp))
    rw [ColdBox.ceiling]
    rcases min_choice (cap m j d) (ColdBox.ceiling m j ds) with hh|hh
    · rwa [hh]
    · rwa [hh]

end HawkingRadiation.Uniform.ColdBox
