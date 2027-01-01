import YangEvenCuts.StartingEnvelopeBound
import YangEvenCuts.EnvelopeEndpoint

namespace YangEvenCuts

theorem envelope_inverse_lower (r s t:ℕ) (hr:0<r) (hrs:r≤s) (hst:s≤t) :
    let F:=maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)
    (Real.exp (-8))/(3*(r:ℝ))≤(F/weightedEnvelope r s t)^2 := by
  let F:=maximalVolumeSq (2*(r+s+t)) (2*r) (2*s) (2*t)
  let W:=weightedEnvelope r s t
  have hW:0<W:=weightedEnvelope_pos _ _ _
  have hF:0<F:=sq_pos_of_pos (maxVolume_pos _ _ _)
  have hm:W/F≤Real.exp 4*Real.sqrt (3*(r:ℝ)) :=
    (div_le_div_of_nonneg_left hW.le (yang_pos _ _ _) (maxVolume_yang_lower _ _ _)).trans
      (envelope_yang_ratio_bounds r s t hr hrs hst).2
  have hh:=pow_le_pow_left₀ (div_nonneg hW.le hF.le) hm 2
  rw [mul_pow,Real.sq_sqrt (by positivity),← Real.exp_nat_mul] at hh
  norm_num at hh
  change Real.exp (-8)/(3*(r:ℝ))≤(F/W)^2
  have hR:0<(r:ℝ):=by exact_mod_cast hr
  rw [div_pow]
  apply (div_le_div_iff₀ (by positivity) (sq_pos_of_pos hW)).mpr
  rw [Real.exp_neg]
  rw [mul_comm,← div_eq_mul_inv]
  apply (div_le_iff₀ (Real.exp_pos _)).mpr
  have hp:0<F^2:=sq_pos_of_pos hF
  rw [div_pow] at hh
  have hbound:W^2≤Real.exp 8*(3*(r:ℝ))*F^2:=(div_le_iff₀ hp).mp hh
  nlinarith only [hbound]

end YangEvenCuts
