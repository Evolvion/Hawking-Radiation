import HawkingRadiation.ColdBoxProbe

/-! # Turning failed luminosity into quantitative speed floors -/
open Set Real
noncomputable section

namespace HawkingRadiation.Uniform.ColdBox
open Transfer

variable {e : Exterior} {a : ℝ} {ds : List Test}
    {L M H D s m n : ℕ} {ts : List ℕ}

abbrev speed (e : Exterior) := thermal e (horizonScale e)

structure Quiet (e : Exterior) : Prop where
  cold : e.τ ≤ 0.11
  low : luminosity (exteriorSpectrum e) ≤ 1+e.τ/8

theorem Quiet.scale (h : Quiet e) : horizonScale e ≤ 0.00876 := by
  rw [horizonScale,div_le_iff₀ (by positivity)]
  linarith only [h.cold,Warm.pi_lo]

theorem Quiet.start (h : Quiet e) : horizonScale e < 0.0088 := by linarith [h.scale]

def excluded (ds : List Test) : Prop :=
  ∀ e : Exterior, Quiet e → hits (speed e) (horizonScale e) ds → False

def above (ds : List Test) (L H D : ℕ) :=
  ∀ e : Exterior, Quiet e → hits (speed e) (horizonScale e) ds →
    ∀ r ∈ Icc (read L) (read H), 1-read D < speed e r

theorem exclude (hm : 0 < m) (hw : test s m n ds ts = true) : excluded ds := by
  intro e h hds
  exact h.low.not_gt (test_ok ⟨h.start,hm,hds⟩ h.cold hw)

theorem raise (hl : 8800 ≤ L) (h : excluded ((L,H,D)::ds)) : above ds L H D := by
  intro e he hd r hr
  by_contra! hle
  have ht := he.start.trans_le ((show (0.0088:ℝ) ≤ read L from
    (by norm_num [read,scale] : (0.0088:ℝ) = read 8800).trans_le (read_mono hl)).trans hr.1)
  apply h e he
  intro d hmem
  rcases List.mem_cons.mp hmem with rfl|hh
  · exact ⟨read_nn L,read_nn D,r,hr,ht,hle⟩
  exact hd _ hh

theorem above.join (h : above ds L M D) (h' : above ds M H D) : above ds L H D := by
  intro e he hd r hr
  rcases le_total r (read M) with hm|hm
  · exact h e he hd _ ⟨hr.1,hm⟩
  exact h' e he hd _ ⟨hm,hr.2⟩

theorem nil_hits (e : Exterior) : hits (speed e) (horizonScale e) [] := by simp [hits]

end HawkingRadiation.Uniform.ColdBox
