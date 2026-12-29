import HawkingRadiation.WarmRational

/-! A rational majorant of the Gaussian on the whole half-line.
Its ten poles give signed Poisson averages at strictly imaginary frequencies.
Both signs are evaluated on a single comparison profile. -/
noncomputable section
namespace HawkingRadiation.Uniform.ColdBox
open Warm Real MeasureTheory Set Filter
open scoped Topology

def poles : Poles := [
  (14,1246267962671880),
  (15,-5833918373659906),
  (17,40905372026252120),
  (18,-68467104712584752),
  (20,66755253200103496),
  (22,-59208110021033560),
  (24,31859600256190440),
  (27,-10576623149025786),
  (29,3584940154544800),
  (32,-264677203439580)]

def charge (f : ℝ → ℝ) := linear f poles / 10^12

private def certificate : List ℤ := [
  393257229985445875776583254685425369157095300522372439716977077911552000000,
  -261320751228540298481049111681840406047232111412228832031732515471360000000,
  53474530412819283532781447548228299926444734368551462465221555126272000000,
  -1687092191806785879146097397552948961129956192546256733721514213376000000,
  -27053091164476066583289310805762416242481144221280343375027896320000000,
  751700324300822038168698412416425577106804816526770476238346649600000,
  17246242247083594663236923282198805432397603486905065313140736000000,
  68620461740701419643523520813311819251977514127588387821977600000,
  -1343408450632183587339271550970235005679690548248270654668800000,
  -19305511296377755106456097790905432927270200416269238272000000,
  -78768993677172008772618952461822993011551677281426472960000,
  616311269956117013284425010123668559892275173261312000000,
  12557201714639047595640848184907946559313015776215040000,
  15341611172348639930148823841963103477580840304640000,
  -2550124887846663543963323713355863837508968120320000,
  -1732940868348943986989023236476796615524352000000,
  837022693414257334197189948791486781849600000000,
  -6496804596999504481195124774466109440000000000,
  16910230944794057662693034162304000000000000,
  -13206992210054191078106858100000000000000,
  1441877928988847992202812500000000000,
  1127671173142296145202636718750000]

private lemma certificate_nonneg (x : ℝ) (hx : 0 ≤ x) : 0 ≤ Poly.eval x certificate :=
  Poly.sound certificate [1,2,3,20,32,98,315,1243] (c := 0)
    (by simpa using hx) (by decide +kernel)

private def taylor (x : ℝ) := ∑ i ∈ Finset.range 13, x^i/(i.factorial:ℝ)

private def major (x : ℝ) := charge (fun σ => σ^2/(σ^2+225/4*x))

private def denominator (x : ℝ) :=
  (4*14^2+225*x)*
  (4*15^2+225*x)*
  (4*17^2+225*x)*
  (4*18^2+225*x)*
  (4*20^2+225*x)*
  (4*22^2+225*x)*
  (4*24^2+225*x)*
  (4*27^2+225*x)*
  (4*29^2+225*x)*
  (4*32^2+225*x)

set_option maxHeartbeats 9000000 in
private lemma certificate_eq (x : ℝ) (hx : 0 ≤ x) :
    (major x * taylor x - 1) * (16^21*10^12*479001600 * denominator x) =
      Poly.eval (16*x) certificate := by
  norm_num [major,charge,poles,linear,taylor,Finset.sum_range_succ,Nat.factorial,
    certificate,Poly.eval,denominator]
  field_simp
  ring

private lemma majorant_base (k : ℝ) :
    gauss 7.5 k ≤ charge (fun σ => σ^2/(σ^2+k^2)) := by
  let x := (k/7.5)^2
  have hx : 0 ≤ x := sq_nonneg _
  have hp : 0 < 16^21*10^12*479001600 * denominator x := by unfold denominator; positivity
  have he := certificate_nonneg (16*x) (by positivity)
  rw [← certificate_eq x hx] at he
  have hu := sub_nonneg.mp (nonneg_of_mul_nonneg_left he hp)
  have ht : 0 ≤ taylor x := by unfold taylor; positivity
  have hg := (pos_of_mul_pos_left (zero_lt_one.trans_le hu) ht).le
  have hh := hu.trans (mul_le_mul_of_nonneg_left (sum_le_exp_of_nonneg hx 13) hg)
  have hscale : 225/4*x = k^2 := by unfold x; ring
  unfold major at hh
  simp_rw [hscale] at hh
  rw [gauss,exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  exact hh

theorem majorant {s : ℝ} (hs : 0 < s) (k : ℝ) :
    gauss (7.5*s) k ≤ charge (fun σ => (s*σ)^2/((s*σ)^2+k^2)) := by
  have he : gauss (7.5*s) k = gauss 7.5 (k/s) := by
    rw [gauss,gauss,div_right_comm k,← div_mul_eq_div_div]
  have hr (σ : ℝ) : σ^2/(σ^2+(k/s)^2) = (s*σ)^2/((s*σ)^2+k^2) := by
    have hu : (s*σ)^2+k^2 = (σ^2+(k/s)^2)*s^2 := by field_simp
    rw [hu,mul_pow,mul_comm (s^2),mul_div_mul_right _ _ (pow_ne_zero _ hs.ne')]
  rw [he]
  simpa only [hr] using majorant_base (k/s)

end HawkingRadiation.Uniform.ColdBox
