import HawkingRadiation.SignRun
import HawkingRadiation.SignFar
import HawkingRadiation.SignFarSize
import HawkingRadiation.WaveCertBin

/-! # Checked initialization of the outgoing Schwarzschild trajectory -/

open Set
noncomputable section
namespace HawkingRadiation.Pack.Schwarzschild

open Response.Endpoint WaveCert

/-- On the far interval the tangent of f is
d(2r-3-4d)/r², where d is the spike distance from the horizon. -/
def tail (f : Bin) (R : ℚ) : TailData :=
  let d := (1:ℚ)/10000
  tailData f R 1 0 (-2*d) (-d*(3+4*d))

def start (f : Bin) (R : ℚ) (n m : ℕ) : Data :=
  let t := tail f R
  (R,t.result n m,t.tangent n m)

def startRowError : ℝ := 51/10^16

def startPairedError : ℝ := 440002/10^16

variable {R : ℚ} {n m : ℕ} {k x : ℝ} {f : Bin}

theorem accurate_tail (hx : |x| ≤ 1) (hr : 8 ≤ (R:ℝ)) (hf : scale*k = f.freq x) :
    (tail f R).Accurate x (scale*k*R) (1/R) 0 (tailA R) (tailB R) := by
  have hh := tail_accurate (f := f) (R := R) (M := 1) (N := 0)
    (A := -2*(1/10000)) (B := -(1/10000)*(3+4*(1/10000))) (μ := 1) (ν := 0)
    (a := -2*(Response.Endpoint.radius-1))
    (b := -(Response.Endpoint.radius-1)*(3+4*(Response.Endpoint.radius-1)))
    hx (by linarith) (by norm_num) (by norm_num)
    (by norm_num [Response.Endpoint.radius]) (by norm_num [Response.Endpoint.radius])
  rw [← hf,zero_div] at hh
  exact hh

theorem start_ok (hn₀ : 0 < n) (hn : n ≤ 128) (hx : |x| ≤ 1) (hf : scale*k = f.freq x)
    (hk : 0 < k) (hw : scale*k ≤ 4) (hr : 8 ≤ (R:ℝ))
    (hz : 32 ≤ scale*k*R) (hZ : scale*k*R ≤ 48) (hc : (tail f R).dual n m) :
    Track k x n (start f R n m) startRowError startPairedError := by
  obtain ⟨M,U,w,v,hM,hU,hw',hw'',hv',hv''⟩ :=
    TailData.dual_ok hn₀ hn hx (accurate_tail hx hr hf) hc
  have hl : Response.Endpoint.radius ≤ (R:ℝ) := by unfold Response.Endpoint.radius; linarith
  have hl' := radius_gt.trans_le hl
  have ho := (far_approx hk hw hr hz hZ hM hU).recenter hk hl' hw'' hv''
  have hs := FarEnd.far_size hr hz hZ hM hU (by norm_num) (by norm_num)
  refine ⟨hl,hZ,w,v,hw',hv',ho.mono (by norm_num [startRowError])
    (by norm_num [startPairedError]),?_⟩
  have he := N_sub (farRowChange (scale*k*R) (1/R) 0 (tailA R) (tailB R) M U)
    (farRowChange (scale*k*R) (1/R) 0 (tailA R) (tailB R) M U-v)
  rw [sub_sub_cancel] at he
  change N v ≤ 1000+5000*travel k R+startRowError
  unfold startRowError
  linarith only [he,hs,hv'',(travel_range hk hw hl hZ).1]

end HawkingRadiation.Pack.Schwarzschild
