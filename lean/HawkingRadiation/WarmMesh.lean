import HawkingRadiation.WarmComparison

/-!
# Equal steps in inverse radius

This instantiates the analytic comparison for the staircase used by the
warm checker. The index j includes the first j finite panels. The final
panel extends to infinity at unit speed.
-/
noncomputable section
namespace HawkingRadiation.Uniform.Stair
open Set Filter MeasureTheory Real
open scoped Topology

variable {l r x y s : ℝ} {e : Exterior} {n j : ℕ}

private def inside (x u : ℝ) :=
  (1-x)*u^2+x*u+x/8*(max (3*u-1) 0)^2

private def outside (x r : ℝ) := 1-(7/4-49*x/32)/r

private lemma inner_form (x : ℝ) (hr : r ≤ 4) :
    profile x r = min (1-1/r) (inside x (1-1/r)) := by
  simp only [profile,ite_eq_left hr,inside]
  congr 1
  ring

private lemma outer_form (x : ℝ) (hr : 4 ≤ r) :
    profile x r = min (1-1/r) (outside x r) := by
  rcases hr.eq_or_lt with rfl|hh
  · rw [inner_form x le_rfl]
    congr 1
    norm_num [inside,outside]
    ring
  simp only [profile,ite_eq_right hh.not_ge,outside]

theorem profile_monotone (hx : x ∈ Ioc (0:ℝ) 1) :
    MonotoneOn (profile x) (Ici 1) := by
  have hn := sub_nonneg.mpr hx.2
  have hp := hx.1
  have hu {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) : 1-1/a ≤ 1-1/b :=
    sub_le_sub_left (one_div_le_one_div_of_le (zero_lt_one.trans_le ha) hab) 1
  have hi {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 4) :
      profile x a ≤ profile x b := by
    have hh := hu ha hab
    have ha' := zero_lt_one.trans_le ha
    have hp' := sub_nonneg.mpr ((div_le_one ha').mpr ha)
    rw [inner_form x (hab.trans hb),inner_form x hb]
    apply min_le_min hh
    unfold inside
    gcongr
  have ho {a b : ℝ} (ha : 4 ≤ a) (hab : a ≤ b) : profile x a ≤ profile x b := by
    rw [outer_form x ha,outer_form x (ha.trans hab)]
    exact min_le_min (hu (by linarith) hab) (sub_le_sub_left
      (div_le_div_of_nonneg_left (by linarith [hx.2]) (by linarith) hab) _)
  intro l hl r _ hlr
  rcases le_total r 4 with h|h
  · exact hi hl hlr h
  rcases le_total 4 l with hh|hh
  · exact ho hh hlr
  exact (hi hl hh le_rfl).trans (ho le_rfl h)

def radius (n j : ℕ) := (n:ℝ)/((n:ℝ)-j)

def product (x : ℝ) (n : ℕ) : ℕ → ℝ → State
  | 0 => fun _ => (1,0)
  | j+1 => fun k => step (density x (radius n (j+1))) (radius n j) (radius n (j+1))
      k (product x n j k)

lemma radius_zero (hn : 0 < n) : radius n 0 = 1 := by
  simp [radius,hn.ne']

lemma radius_step (hj : j+1 < n) : radius n j < radius n (j+1) := by
  have hj' : ((j+1:ℕ):ℝ) < n := by exact_mod_cast hj
  exact div_lt_div_of_pos_left (by exact_mod_cast (show 0 < n by omega) : 0 < (n:ℝ)) (sub_pos.mpr hj')
    (sub_lt_sub_left (by push_cast; linarith) _)

lemma radius_gt (hj : 0 < j) (hn : j < n) : 1 < radius n j := by
  have hj' : (j:ℝ) < n := by exact_mod_cast hn
  rw [radius,one_lt_div (sub_pos.mpr hj')]
  exact sub_lt_self _ (by positivity)

theorem product_plan (hx : x ∈ Ioc (0:ℝ) 1) (hj : 0 < j) (hn : j < n) :
    Plan x (radius n j) (product x n j) := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hr := radius_gt hj hn
    have hp : 0 < density x (radius n (j+1)) :=
      div_pos (div_pos hx.1 (by positivity)) (profile_pos hx.1 hr)
    have hh {l : ℝ} (hl : 1 ≤ l) (t : ℝ) (ht : t ∈ Ioo l (radius n (j+1))) :
        density x (radius n (j+1)) ≤ density x t :=
      div_le_div_of_nonneg_left (div_nonneg hx.1.le (by positivity))
        (profile_pos hx.1 (hl.trans_lt ht.1))
        (profile_monotone hx (hl.trans ht.1.le) hr.le ht.2.le)
    cases j with
    | zero =>
      rw [product,radius_zero (by omega),product]
      exact .first hr hp (hh le_rfl)
    | succ i =>
      exact .next (ih (by omega) (by omega)) (radius_step hn) hp
        (hh (radius_gt (by omega) (by omega)).le)

def meshCost (x s : ℝ) (n : ℕ) := testCost s x (radius n (n-1)) (product x n (n-1))

/-- The gap is a concrete integral inequality for the finite product; the
analytic statement has no hypothesis about transmission of the exterior. -/
theorem mesh_test (hx : 0 < x) (hτ : e.τ ∈ Icc x y) (hs : 0 < s) (hn : 2 ≤ n)
    (hgap : W s*y/8 < threshold s (y/(4*π)) - meshCost x s n) :
    1+e.τ/8 < luminosity (exteriorSpectrum e) :=
  ((product_plan (x := x) (j := n-1) (n := n) ⟨hx,hτ.1.trans e.temperature.2⟩
    (by omega) (by omega)).certificate hx hs).2 y hgap e hτ

/-- Independently of the scalar inequality, the continuum cost being
checked is a genuine integrable function. -/
theorem mesh_integrable (hx : x ∈ Ioc (0:ℝ) 1) (hs : 0 < s) (hn : 2 ≤ n) :
    IntegrableOn (loss s (terminal x (radius n (n-1)) (product x n (n-1)))) (Ioi 0) :=
  ((product_plan (j := n-1) (n := n) hx (by omega) (by omega)).certificate hx.1 hs).1

end HawkingRadiation.Uniform.Stair
