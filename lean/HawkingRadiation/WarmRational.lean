import HawkingRadiation.WarmPoly
import HawkingRadiation.WarmMesh

/-! A rational majorant of the Gaussian on the whole half-line.
Its eight poles give signed Poisson averages at strictly imaginary frequencies.
Both signs are evaluated on a single comparison profile. -/
noncomputable section
namespace HawkingRadiation.Uniform.Warm
open Real MeasureTheory Set Filter
open scoped Topology

abbrev Poles := List (ℕ × ℤ)

def poles : Poles := [
  (16,-309242484016980),
  (18,2837960958643718),
  (20,-8939230299390976),
  (22,11922632208326112),
  (25,-9834055422633710),
  (28,6280091021236535),
  (31,-2216327520881507),
  (35,259171552898059)]

def linear (f : ℝ → ℝ) : Poles → ℝ
  | [] => 0
  | (σ,q)::p => q * f σ + linear f p

def charge (f : ℝ → ℝ) := linear f poles / 10^12

private def certificate : List ℤ := [
  70344989817039630825474004011868754223657123840000000000,
  979945298211930436980983606920099141959764095795200000000,
  -222686283385838968766304660953427337504079059353600000000,
  8491279522736841765377302209026067806149410816000000000,
  631516727014781361189865724502981686869150924800000000,
  1175919162410512474533305179646741509570560000000000,
  -459962707560190687184155532798781662146068480000000,
  -9449433077913593622836759235325058623733760000000,
  27219333330567926331467332975839726796800000000,
  4784237231652455161981803476321965178880000000,
  118595492560187639060292029106251366400000000,
  -12649191430133845212352022612592820224000000,
  17648052049638290185040597513011200000000,
  15215430661497381197740085968969728000000,
  -324459452446320978430788831436800000000,
  2615144722973156020480267050000000000,
  -9024623410906653243372843750000000,
  11241612191405865985400390625000]

private lemma certificate_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Poly.eval x certificate :=
  Poly.sound certificate [4,6,8,33,37,47,104,184,293] (c := 0)
    (by simpa using hx) (by decide +kernel)

private def taylor (x : ℝ) := ∑ i ∈ Finset.range 11, x^i/(i.factorial:ℝ)

private def major (x : ℝ) := charge (fun σ => σ^2/(σ^2+225/4*x))

private def denominator (x : ℝ) :=
  (4*16^2+225*x)*
  (4*18^2+225*x)*
  (4*20^2+225*x)*
  (4*22^2+225*x)*
  (4*25^2+225*x)*
  (4*28^2+225*x)*
  (4*31^2+225*x)*
  (4*35^2+225*x)

set_option maxHeartbeats 3000000 in
private lemma certificate_eq (x : ℝ) (hx : 0 ≤ x) :
    (major x * taylor x - 1) * (8^17*10^12*3628800 * denominator x) =
      Poly.eval (8*x) certificate := by
  norm_num [major,charge,poles,linear,taylor,Finset.sum_range_succ,Nat.factorial,
    certificate,Poly.eval,denominator]
  field_simp
  ring

lemma majorant (k : ℝ) :
    gauss 7.5 k ≤ charge (fun σ => σ^2/(σ^2+k^2)) := by
  let x := (k/7.5)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hp : 0 < 8^17*10^12*3628800 * denominator x := by unfold denominator; positivity
  have he := certificate_nonneg (8*x) (by positivity)
  rw [← certificate_eq x hx] at he
  have hu := sub_nonneg.mp (nonneg_of_mul_nonneg_left he hp)
  have ht : 0 ≤ taylor x := by unfold taylor; positivity
  have hg := (pos_of_mul_pos_left (zero_lt_one.trans_le hu) ht).le
  have hh := hu.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx 11) hg)
  have hscale : 225/4*x = k^2 := by unfold x; ring
  unfold major at hh
  simp_rw [hscale] at hh
  rw [gauss,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  exact hh

end HawkingRadiation.Uniform.Warm
