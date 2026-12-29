import HawkingRadiation.FiniteFlowEnds

/-! The canonical physical s-wave spectrum of an exterior. Construct the
waves, prove phase and wall independence, and specialize the hot estimate. -/
noncomputable section
namespace HawkingRadiation.Uniform

open MeasureTheory Set Real Filter Transfer
open scoped Topology

variable {g : ℝ → ℝ} {a b k t : ℝ}

/-- The free-end conditions determine the transmission uniquely, even if the
complex phases of the two waves and the wall radius are chosen differently. -/
theorem wave_independence (hg : Speed g t) (ht : 0 < t) (hk : 0 < k)
    {P Q P' Q' : Solution g k (Ioi t)}
    (ho : Outgoing P) (hi : Incoming Q) (ho' : Outgoing P') (hi' : Incoming Q')
    (ha : t < a) (hb : t < b) : P.D Q a = P'.D Q' b := by
  let l (n : ℕ) := t+1/(n+1:ℝ)
  let r (n : ℕ) := t+(n+1:ℝ)
  have hl (n : ℕ) : t < l n := lt_add_of_pos_right _ (by positivity)
  have hr (n : ℕ) : l n ≤ r n := by
    refine add_le_add_right ((div_le_one (by positivity : 0 < (n+1:ℝ))).mpr ?_ |>.trans ?_) t
    · simp
    · simp
  have hl' : Tendsto l atTop (𝓝 t) := by
    simpa [l] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add t
  have hr' : Tendsto r atTop atTop :=
    tendsto_atTop_add_const_left _ t (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hc (n : ℕ) : ContinuousOn (fun u => 1/g u) (Icc (l n) (r n)) :=
    fun u hu => (continuousAt_const.div (hg.diff ((hl n).trans_le hu.1)).continuousAt
      (hg.pos ((hl n).trans_le hu.1)).ne').continuousWithinAt
  choose p hp using fun n => finite_wave (hg.radius_pos (hl n)) (hr n) _ (hc n)
    (fun u hu => one_div_nonneg.mpr (hg.pos ((hl n).trans hu.1)).le) k
  have he := tendsto_nhds_unique (transmission_limit ho hi hg ht hk ha hl hl' hr' p hp)
    (transmission_limit ho' hi' hg ht hk hb hl hl' hr' p hp)
  rw [Solution.D,Solution.D,he]

theorem exists_physical (hg : Speed g t) (ht : 0 < t) :
    ∃ D, PhysicalSpectrum g t D := by
  choose P hP using fun k hk => exists_outgoing hg (k := k) hk
  choose Q hQ using exists_incoming hg ht
  refine ⟨fun k => if h : 0 < k then (P k h).D (Q k) (t+1) else 0,?_⟩
  intro k hk
  exact ⟨P k hk,Q k,hP k hk,hQ k,t+1,by linarith, by simp only [dite_eq_left hk]⟩

lemma PhysicalSpectrum.eq_wave {D : ℝ → ℝ} (h : PhysicalSpectrum g t D)
    (hg : Speed g t) (ht : 0 < t) (hk : 0 < k)
    {P Q : Solution g k (Ioi t)} (ho : Outgoing P) (hi : Incoming Q) (ha : t < a) :
    D k = P.D Q a := by
  obtain ⟨P',Q',ho',hi',b,hb,he⟩ := h k hk
  exact he.trans (wave_independence hg ht hk ho' hi' ho hi hb ha)

lemma PhysicalSpectrum.unique {D D' : ℝ → ℝ} (h : PhysicalSpectrum g t D)
    (h' : PhysicalSpectrum g t D') (hg : Speed g t) (ht : 0 < t) :
    EqOn D D' (Ioi 0) := by
  intro k hk
  obtain ⟨P,Q,ho,hi,a,ha,he⟩ := h' k hk
  exact (h.eq_wave hg ht hk ho hi ha).trans he.symm

def horizonScale (e : Exterior) := e.τ/(4*π)

lemma horizonScale_pos (e : Exterior) : 0 < horizonScale e :=
  div_pos e.temperature.1 (by positivity)

def exteriorSpectrum (e : Exterior) :=
  (Ioi (0:ℝ)).indicator (exists_physical (thermal_speed e (horizonScale_pos e))
    (horizonScale_pos e)).choose

theorem exteriorSpectrum_physical (e : Exterior) :
    PhysicalSpectrum (thermal e (horizonScale e)) (horizonScale e) (exteriorSpectrum e) := by
  intro k hk
  rw [exteriorSpectrum, indicator_of_mem (show k ∈ Ioi (0:ℝ) from hk)]
  exact (exists_physical (thermal_speed e (horizonScale_pos e))
    (horizonScale_pos e)).choose_spec k hk

theorem exteriorSpectrum_measurable (e : Exterior) : Measurable (exteriorSpectrum e) :=
  (exists_physical (thermal_speed e (horizonScale_pos e)) (horizonScale_pos e)).choose_spec.measurable
    (thermal_speed e (horizonScale_pos e)) (horizonScale_pos e)
    (thermal_envelope e (horizonScale_pos e))

theorem exteriorSpectrum_integrable (e : Exterior) :
    IntegrableOn (fun k => exteriorSpectrum e k * weight k) (Ioi 0) :=
  (exteriorSpectrum_physical e).integrable (thermal_speed e (horizonScale_pos e))
    (horizonScale_pos e) (thermal_envelope e (horizonScale_pos e))

theorem exterior_log_budget (e : Exterior) :
    IntegrableOn (fun k => -log (unscale (horizonScale e) (exteriorSpectrum e) k)) (Ioi 0) ∧
    (∫ k in Ioi 0, -log (unscale (horizonScale e) (exteriorSpectrum e) k)) ≤ π^2/e.τ := by
  have hh := (exteriorSpectrum_physical e).log_integral (thermal_speed e (horizonScale_pos e))
    (horizonScale_pos e) (thermal_envelope e (horizonScale_pos e))
  have ht := e.temperature.1
  rwa [show π/(4*horizonScale e) = π^2/e.τ by unfold horizonScale; field_simp] at hh

/-- The physical high-temperature bound requires only the exterior axioms
and the lower endpoint of the temperature range. -/
theorem hot_exterior (e : Exterior) (hτ : 0.65 ≤ e.τ) :
    1.1275 < luminosity (exteriorSpectrum e) ∧
    1+e.τ/8 < luminosity (exteriorSpectrum e) :=
  hot_physical e hτ (exteriorSpectrum_physical e)

end HawkingRadiation.Uniform
