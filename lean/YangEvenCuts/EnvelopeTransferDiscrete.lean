import YangEvenCuts.EnvelopeTransfer
import YangEvenCuts.TransferConstant

namespace YangEvenCuts

theorem particleR_triple (r s t:ℕ) (hn:0<r+s+t) :
    particleR (r+s+t) r=(r:ℝ)*((s:ℝ)+t)/((r:ℝ)+s+t) := by
  unfold particleR
  push_cast
  have h : ((r:ℝ)+s+t)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  ring

theorem particleR_triple₂ (r s t:ℕ) (hn:0<r+s+t) :
    particleR (r+s+t) s=(s:ℝ)*((r:ℝ)+t)/((r:ℝ)+s+t) := by
  unfold particleR
  push_cast
  have h : ((r:ℝ)+s+t)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  field_simp
  ring

theorem gapLog_ratio (A B C:ℝ) (ha:0<A) (hb:0<B) (hc:0≤C) :
    gapLog C B-gapLog C A=Real.log (A*(B+C)/(B*(A+C))) := by
  have hB : 0<B+C := by linarith
  have hA : 0<A+C := by linarith
  unfold gapLog
  rw [Real.log_div (mul_ne_zero ha.ne' hB.ne') (mul_ne_zero hb.ne' hA.ne'),
    Real.log_mul ha.ne' hB.ne',Real.log_mul hb.ne' hA.ne']
  ring

theorem particleR_gapLog_ratio (r s t:ℕ) (hr:0<r) (hs:0<s) :
    gapLog (t:ℝ) s-gapLog (t:ℝ) r =
      Real.log (particleR (r+s+t) r/particleR (r+s+t) s) := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have ht' : 0≤(t:ℝ) := by positivity
  rw [gapLog_ratio _ _ _ hr' hs' ht',particleR_triple r s t (by omega),
    particleR_triple₂ r s t (by omega)]
  congr 1
  have hn : 0<(r:ℝ)+s+t := by positivity
  have hB : 0<(s:ℝ)+t := by positivity
  have hA : 0<(r:ℝ)+t := by positivity
  field_simp

theorem discreteEnvelope_transfer (r s t h:ℕ) (hr:0<r) (hs:0<s) (hh:h≤s) :
    (particleR (r+s+t) r/particleR (r+s+t) s)^h *
      weightedEnvelope (r+h:ℕ) (s-h:ℕ) t≤weightedEnvelope r s t := by
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have ht' : 0≤(t:ℝ) := by positivity
  have hh' : (h:ℝ)≤s := by exact_mod_cast hh
  have hp : 0<particleR (r+s+t) r/particleR (r+s+t) s :=
    div_pos (particleR_pos hr (by omega)) (particleR_pos hs (by omega))
  have H := weightedEnvelope_transfer r s t h hr' hs' ht' (by positivity) hh'
  rw [particleR_gapLog_ratio r s t hr hs,← Real.log_pow,Real.exp_log (pow_pos hp _)] at H
  push_cast
  rw [Nat.cast_sub hh]
  exact H

end YangEvenCuts
