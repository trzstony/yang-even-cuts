import YangEvenCuts.EnvelopeEndpoint
import YangEvenCuts.ConcentrationLemma42

namespace YangEvenCuts

theorem actual_concentrationSigma_bound (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    concentrationSigma r (transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t))≤
      (5+Real.log (3*(r:ℝ))/2)/Real.sqrt r := by
  let K:=transferConstant (2*(r+s+t)) (2*r) (2*s) (2*t)
      (particleR (r+s+t) r) (particleR (r+s+t) s) (particleR (r+s+t) t)
  have hK : 1≤K := actual_K_ge_one
  have h:=transferConstant_actual_sqrt_bound r s t hr hrs hst
  have hlog := Real.log_le_log (show 0<K by linarith) h
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.2 (by positivity)).ne',
    Real.log_exp,Real.log_sqrt (by positivity)] at hlog
  unfold concentrationSigma
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  linarith

end YangEvenCuts
