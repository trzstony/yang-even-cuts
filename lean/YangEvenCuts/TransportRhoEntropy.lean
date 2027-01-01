import YangEvenCuts.TransportNeighbor
import YangEvenCuts.EnvelopeEndpoint
namespace YangEvenCuts
set_option maxHeartbeats 400000

theorem transportRho_swap12 (a b c:ℕ):transportRho a b c=transportRho b a c:=by
  unfold transportRho
  rw [show b+a+c=a+b+c by omega, maxVolume_swap12 (by omega) (by omega) (by omega) (even_two_mul a) (even_two_mul b),yang_swap₁₂]

theorem transportRho_swap23 (a b c:ℕ):transportRho a b c=transportRho a c b:=by
  unfold transportRho
  rw [show a+c+b=a+b+c by omega,maxVolume_swap23 (by omega) (by omega) (by omega) (even_two_mul b) (even_two_mul c),yang_swap₂₃]

theorem transportRho_entropy (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t):
    transportRho r s t≤(2*Real.exp 2)*(r:ℝ)^(1/4:ℝ):=by
  have hY:=yang_pos r s t
  have he:=maximalVolumeSq_le_weightedEnvelope r s t
  have hh:transportRho r s t^2≤Real.exp 4*Real.sqrt (3*(r:ℝ)):=by
    unfold transportRho
    rw [div_pow,Real.sq_sqrt hY.le]
    exact (div_le_div_of_nonneg_right he hY.le).trans (envelope_yang_ratio_bounds r s t hr hrs hst).2
  have hr0:0<(r:ℝ):=by exact_mod_cast hr
  apply le_of_sq_le_sq _ (by positivity)
  apply hh.trans
  have hs:Real.sqrt (3*(r:ℝ))≤2*Real.sqrt r:=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity),mul_pow,Real.sq_sqrt hr0.le]
    linarith
  rw [mul_pow,mul_pow,←Real.exp_nat_mul,←Real.rpow_mul_natCast hr0.le,show (2:ℕ)*(2:ℝ)=4 by norm_num]
  have hsq:Real.sqrt r=(r:ℝ)^(1/2:ℝ):=Real.sqrt_eq_rpow _
  rw [hsq] at hs
  norm_num only [Nat.cast_ofNat,mul_comm (1/4:ℝ),show (2:ℝ)*(1/4)=1/2 by norm_num]
  nlinarith only [mul_le_mul_of_nonneg_left hs (Real.exp_nonneg 4),show 0≤Real.exp 4*((r:ℝ)^(1/2:ℝ)) by positivity]
end YangEvenCuts
