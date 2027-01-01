import YangEvenCuts.SectorThreeRatio
namespace YangEvenCuts
set_option maxHeartbeats 500000

theorem sector_yang_shift_iter (r s t j:ℕ) (hj:j≤r) (hs:0<s) (hst:s≤t):
    yang (r-j) s (t+j)≤(3*(r:ℝ)/(s:ℝ))^j*yang r s t:=by
  induction j with
  | zero=>simp
  | succ j ih=>
    have H:=sector_yang_shift_bound (r-(j+1)) s (t+j) hs (by omega)
    rw [show r-(j+1)+1=r-j by omega,show t+j+1=t+(j+1) by omega] at H
    have hstep:yang (r-(j+1)) s (t+(j+1))≤ (3*(r:ℝ)/(s:ℝ))*yang (r-j) s (t+j):=by
      apply (div_le_iff₀ (yang_pos _ _ _)).mp
      refine H.trans ?_
      have HR:((r-(j+1):ℕ):ℝ)+1≤r:=by exact_mod_cast (show r-(j+1)+1≤r by omega)
      gcongr
    have hmul:=mul_le_mul_of_nonneg_left (ih (by omega)) (show 0≤3*(r:ℝ)/(s:ℝ) by positivity)
    calc
      _≤_:=hstep
      _≤_:=hmul
      _=_:=by rw [pow_succ]; ring

theorem sector_q_ratio_monotone (a q t k:ℕ) (hk:k≤t) (h:q+k≤t-k+1):
    yang a q t≤yang a (q+k) (t-k):=by
  induction k with
  | zero=>simp
  | succ k ih=>
    have H:=sector_q_ratio_lower a (q+k) (t-(k+1)) (by omega)
    have H':yang a (q+k) (t-k)≤yang a (q+(k+1)) (t-(k+1)):=by
      rw [show t-(k+1)+1=t-k by omega] at H
      simpa [Nat.add_assoc] using (le_div_iff₀ (yang_pos _ _ _)).mp H
    exact (ih (by omega) (by omega)).trans H'

theorem sector_three_cost (r s t j q:ℕ) (hr:r≤s) (hs:0<s) (hst:s≤t)
    (hj:j≤r) (hq:q≤s+j):
    yang (r-j) q (s+t+j-q)≤(6*(r:ℝ)/(s:ℝ))^j*yang r s t:=by
  have hbase:=sector_yang_shift_iter r s t j hj hs hst
  have H:yang (r-j) q (s+t+j-q)≤2^j*yang (r-j) s (t+j):=by
    by_cases Hq:q≤s
    · have HH:=sector_q_ratio_monotone (r-j) q (s+t+j-q) (s-q) (by omega) (by omega)
      rw [show q+(s-q)=s by omega,show s+t+j-q-(s-q)=t+j by omega] at HH
      refine HH.trans ?_
      have hp:1≤(2:ℝ)^j:=one_le_pow₀ (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_right hp (yang_pos (r-j) s (t+j)).le]
    · have HH:=sector_q_ratio_product (r-j) s (t+j) (q-s) (by omega) (by omega)
      rw [show s+(q-s)=q by omega,show t+j-(q-s)=s+t+j-q by omega] at HH
      exact HH.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (yang_pos _ _ _).le)
  calc
    _≤_:=H
    _≤2^j*((3*(r:ℝ)/(s:ℝ))^j*yang r s t):=mul_le_mul_of_nonneg_left hbase (by positivity)
    _=_:=by rw [←mul_assoc,←mul_pow]; congr 2; ring
end YangEvenCuts
