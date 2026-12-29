import HawkingRadiation.WaveCertCases

/-! # From the open ends to the common physical radius -/

open Filter Set Real
open scoped Topology
noncomputable section
namespace HawkingRadiation.WaveCert

open Transfer Pack HawkingRadiation.Uniform

variable {s : Site} {r : Route} {e : Exterior} {x k t : ℝ} {a b : State}
    {P Q : Solution (thermal e t) k (Ioi t)}

theorem thermal_eq (e : Exterior) (ht : 0 < t) (u : ℝ) :
    thermal e t (t*u) = e.g u := by
  rw [thermal,mul_div_cancel_left₀ _ ht.ne']

theorem Site.Valid.core_transfer (he : s.Valid e) (hw : t*k = r.f.freq x)
    (ht : 0 < t) (hx : |x| ≤ 1) (h : r.Bounds s x) (hi : Incoming Q)
    (hc : (r.start s).test r.n 8)
    (hr : run (Charge.step true s.charges.core r.f r.n)
      (1+1/s.H,(r.start s).result r.n 8) r.core = some (s.lo,a)) :
    ∃ U, a.Valid r.n x U ∧
      Close (col Q s.lo) U (1/10^15 + r.core.length*stepError) := by
  obtain ⟨A,hA,hv,hg⟩ := he.core
  have hp := zero_lt_one.trans_le he.height
  have hl : (↑(1+1/s.H):ℝ) ≤ s.lo := Charge.ordered hr
  rw [Rat.cast_add,Rat.cast_div,Rat.cast_one] at hl
  have hs : ∀ y ∈ Ioc (0:ℝ) 1, thermal e t (t*(1+y/s.H)) = coreSpeed s.H A s.charges.τ y := by
    intro y hy
    have hy' := hy.1
    have hu : 1+y/(s.H:ℝ) ≤ s.lo := (add_le_add_right
      (div_le_div_of_nonneg_right hy.2 hp.le) 1).trans hl
    have h₀ : 1 < 1+y/(s.H:ℝ) := lt_add_of_pos_right _ (by positivity)
    rw [thermal_eq e ht,hg _ h₀ hu,coreSpeed]
    field_simp
    ring
  obtain ⟨w,hs',hb⟩ := incoming_core h.pos h.size hx he.height he.temp_pos he.product hA hv
    h.β hc hw hi ht hs
  have hm : ∀ u : ℝ, 1 < u → u ≤ s.lo →
      s.charges.core.Accurate (fun z => thermal e t (t*z)) u := by
    intro u hu hi
    simpa only [Charge.Accurate,thermal_eq e ht] using he.inner u hu hi
  refine Charge.column hr hx h.size hw ht hm hi hs' ?_ h.coreOnly
  rwa [Rat.cast_add,Rat.cast_div,Rat.cast_one]


theorem Site.Valid.layer_transfer {U : Vec} (he : s.Valid e) (hw : t*k = r.f.freq x)
    (ht : 0 < t) (hx : |x| ≤ 1) (h : r.Bounds s x) (hi : Incoming Q)
    (ha : a.Valid r.n x U) (hu : Close (col Q s.lo) U (1/10^15 + r.core.length*stepError))
    (hr : run (ProfileCert.Panel.apply r.n r.m r.f) a s.panels = some b) :
    ∃ V, b.Valid r.n x V ∧ Close (col Q s.hi) V (r.columnCost s) := by
  rcases he.layer with ⟨hl,hh⟩ | ⟨p,m,hp,rfl,hl,el,eu⟩
  · rw [hl,run] at hr
    rw [hh] at hu
    obtain rfl := Option.some.inj hr
    exact ⟨U,ha,by simpa only [Route.columnCost,hl,List.length_nil,Nat.cast_zero,zero_mul,
      add_zero] using hu⟩
  have hh : r.columnCost s ≤ 1 := h.column.trans (by norm_num)
  rw [hl] at hr
  rw [el] at hu
  rw [Route.columnCost,hl] at hh
  rw [Route.columnCost,hl,eu]
  exact hp.wave hr h.size h.a h.b hx hw ht (fun u _ => thermal_eq m.model ht u) hi ha hu hh

theorem Site.Valid.tail_transfer (he : s.Valid e) (hw : t*k = r.f.freq x)
    (ht : 0 < t) (hk : 0 < k) (hx : |x| ≤ 1) (h : r.Bounds s x) (ho : Outgoing P)
    (hc : (r.finish s).test r.n 48)
    (hr : run (Charge.step false s.charges.tail r.f r.n)
      (r.R,(r.finish s).result r.n 48) r.far = some (s.hi,b)) :
    ∃ C, b.Valid r.n x C ∧ Close (row P s.hi) C r.rowCost := by
  obtain ⟨μ,ν,hm,hn,hμ,hν,hg⟩ := he.tail
  have hv := thermal_speed e ht
  have hL : (s.hi:ℝ) ≤ r.R := Charge.ordered hr
  have hz : ∀ u : ℝ, r.R ≤ u → thermal e t (t*u) = 1-μ/u+ν/u^2 :=
    fun u hu => (thermal_eq e ht u).trans (hg u (hL.trans hu))
  have hR := he.wall.trans_le hL
  have hN : |ν| ≤ (r.R:ℝ)^2 := hn.trans (by nlinarith only [h.radius])
  obtain ⟨w,hs,hb⟩ := outgoing_tail h.pos h.size hx hR hμ hν hc hw ho hv ht hk hz
    (hm.trans h.radius) hN h.z.1
  have houter : ∀ u : ℝ, 1 < u → s.hi ≤ u →
      s.charges.tail.Accurate (fun z => thermal e t (t*z)) u := by
    intro u hu hi
    simpa only [Charge.Accurate,thermal_eq e ht] using he.outer u hu hi
  exact Charge.inward hr hx h.size hw ht houter hk hv ho
    (by rw [hw]; exact h.z.2.trans (by norm_num)) hs hb (h.row.trans (by norm_num))

end HawkingRadiation.WaveCert
