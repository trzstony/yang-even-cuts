import YangEvenCuts.SectorTripleCommonEndpoint
namespace YangEvenCuts
set_option maxHeartbeats 500000

theorem sector_q_ratio (a q t:ℕ):
    yang a (q+1) t / yang a q (t+1)=
      (((a:ℝ)+q+1)*((t:ℝ)+1))/(((q:ℝ)+1)*((a:ℝ)+t+1)):=by
  have H:=sector_yang_shift q a t
  rw [yang_swap₁₂ q a (t+1),yang_swap₁₂ (q+1) a t] at H
  calc
    _=(yang a q (t+1)/yang a (q+1) t)⁻¹:=by rw [inv_div]
    _=_:=by rw [H,inv_div]; ring

theorem sector_q_ratio_lower (a q t:ℕ) (h:q≤t):
    1≤yang a (q+1) t/yang a q (t+1):=by
  rw [sector_q_ratio]
  apply (le_div_iff₀ (by positivity)).mpr
  have H:(q:ℝ)≤t:=by exact_mod_cast h
  nlinarith [mul_nonneg (show 0≤(a:ℝ) by positivity) (sub_nonneg.mpr H)]

theorem sector_q_ratio_upper (a q t:ℕ) (h:a≤q+1):
    yang a (q+1) t/yang a q (t+1)≤2:=by
  rw [sector_q_ratio]
  apply (div_le_iff₀ (by positivity)).mpr
  have H:(a:ℝ)≤q+1:=by exact_mod_cast h
  have ht:0≤(t:ℝ)+1:=by positivity
  nlinarith [mul_nonneg (show 0≤(q:ℝ)+1 by positivity) (show 0≤(a:ℝ) by positivity),mul_nonneg (show 0≤(q:ℝ)+1-a by linarith) ht]

theorem sector_q_ratio_product (a q t k:ℕ) (ht:k≤t) (ha:a≤q+1):
    yang a (q+k) (t-k)≤2^(k:ℕ)*yang a q t:=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have hk:k≤t:=by omega
    have ht':t-k=(t-(k+1))+1:=by omega
    have H:=sector_q_ratio_upper a (q+k) (t-(k+1)) (by omega)
    have H':yang a (q+(k+1)) (t-(k+1))≤2*yang a (q+k) (t-k):=by
      rw [←ht'] at H
      exact (div_le_iff₀ (yang_pos _ _ _)).mp H
    have H'':=mul_le_mul_of_nonneg_left (ih hk) (show 0≤(2:ℝ) by norm_num)
    rw [pow_succ]
    nlinarith only [H',H'']

end YangEvenCuts
