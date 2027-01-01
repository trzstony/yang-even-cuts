import YangEvenCuts.StringComparable
import YangEvenCuts.SectorYangRatios
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000

theorem stringDeflate_yang_ratio (k r t:ℕ) :
    yang k r t/yang k (r+1) (t+1)=
      (((r:ℝ)+1)*((t:ℝ)+1)*((k:ℝ)+r+t+2)*((k:ℝ)+r+t+1))/
      (((k:ℝ)+r+1)*((k:ℝ)+t+1)*((r:ℝ)+t+2)*((r:ℝ)+t+1)):=by
  rw [sector_yang_decrement_exact,div_mul_div_comm]
  congr 1 <;> ring

theorem stringDeflate_avoid_ratio (k r t:ℕ):
    (yang k r t/yang k (r+1) (t+1))*
      (((r:ℝ)+t+2)*((r:ℝ)+t+1)/(((k:ℝ)+r+t+2)*((k:ℝ)+r+t+1)))=
      (((r:ℝ)+1)*((t:ℝ)+1))/(((k:ℝ)+r+1)*((k:ℝ)+t+1)):=by
  rw [stringDeflate_yang_ratio]
  field_simp
  <;> ring

theorem stringB_exp_bound (n p k:ℕ) (hn:2≤n):
    stringB n p k≤Real.exp ((k:ℝ)/((n:ℝ)-1))*(p:ℝ)/((p:ℝ)+k):=by
  unfold stringB
  have Hn:(2:ℝ)≤n:=by exact_mod_cast hn
  have H:0<(n:ℝ)-1:=by linarith
  have Hn0:0<(n:ℝ):=by linarith
  have he: (n:ℝ)/((n:ℝ)-1)≤Real.exp (1/((n:ℝ)-1)):=by
    have e:(n:ℝ)/((n:ℝ)-1)=1+1/((n:ℝ)-1):=by field_simp; ring
    rw [e]
    simpa [add_comm] using Real.add_one_le_exp (1/((n:ℝ)-1))
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  calc
    _≤(Real.exp (1/((n:ℝ)-1)))^k:=pow_le_pow_left₀ (by positivity) he _
    _=_:=by rw [←Real.exp_nat_mul,mul_one_div]

theorem stringDeflate_comparable_B (n r s:ℕ) (hn:4≤n) (hrs:r≤s) (hs:2*s≤n):
    stringB (n-2) (r-1) s≤Real.exp ((1:ℝ)/2+3/(2*((n:ℝ)-3)))/2:=by
  have H:=stringB_exp_bound (n-2) (r-1) s (by omega)
  have hp:((r-1:ℕ):ℝ)≤s:=by exact_mod_cast (show r-1≤s by omega)
  have Hn:(4:ℝ)≤n:=by exact_mod_cast hn
  have HS:2*(s:ℝ)≤n:=by exact_mod_cast hs
  have he:(s:ℝ)/(((n-2:ℕ):ℝ)-1)≤1/2+3/(2*((n:ℝ)-3)):=by
    push_cast [Nat.cast_sub (show 2≤n by omega)]
    have hD:0<(n:ℝ)-2-1:=by linarith
    apply (div_le_iff₀ hD).mpr
    have hh:((1:ℝ)/2+3/(2*((n:ℝ)-3)))*((n:ℝ)-2-1)=(n:ℝ)/2:=by
      rw [show (n:ℝ)-2-1=(n:ℝ)-3 by ring]
      have hNZ:(n:ℝ)-3≠0:=by linarith
      field_simp [hNZ]
      <;> ring
    rw [hh]
    linarith only [HS]
  have hpR:((r-1:ℕ):ℝ)/(((r-1:ℕ):ℝ)+s)≤1/2:=by
    by_cases h:r-1+s=0
    · have h0:r-1=0:=by omega
      have h1:s=0:=by omega
      rw [h0,h1]
      norm_num
    · have hpos:0<(((r-1:ℕ):ℝ)+s):=by exact_mod_cast (show 0<r-1+s by omega)
      apply (div_le_iff₀ hpos).mpr
      linarith
  refine H.trans ?_
  rw [mul_div_assoc,div_eq_mul_inv (Real.exp _)]
  exact mul_le_mul (Real.exp_le_exp.mpr he) (by simpa only [one_div] using hpR) (by positivity) (by positivity)

end YangEvenCuts
