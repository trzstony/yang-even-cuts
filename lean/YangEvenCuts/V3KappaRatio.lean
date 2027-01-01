import YangEvenCuts.StringReverse
namespace YangEvenCuts
/-- Exact forward/backward normalization factor added in v3 §11. -/
theorem v3_pairKappa_ratio (n p:ℕ) (hp:0<p) (hpn:p<n):
    pairKappa n (p+1)/pairKappa n p =
      (1+1/(p:ℝ))/(1+1/((n:ℝ)-p)) := by
  have hp0:0<(p:ℝ):=by exact_mod_cast hp
  have hn:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hpn':(p:ℝ)<n:=by exact_mod_cast hpn
  have hdiff:0<(n:ℝ)-p:=by linarith
  have hdiff1:0<(n:ℝ)-p+1:=by linarith
  have hden:0<1+1/((n:ℝ)-p):=by positivity
  unfold pairKappa
  push_cast
  field_simp [hp0.ne',hn.ne',hdiff.ne',hdiff1.ne']
  <;> ring
end YangEvenCuts
