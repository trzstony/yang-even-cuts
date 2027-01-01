import YangEvenCuts.SubsetRatio
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 500000

theorem subset_choose_inclusion_ratio (n j:ℕ) (hn:4≤n) (hj:1≤j) (hjn:j≤n):
    ((n-2).choose (j-1):ℝ)*(1/((n-2:ℕ):ℝ))^(j-1)≤
      Real.exp 3*(j:ℝ)*((n.choose j:ℝ)*(1/(n:ℝ))^j):=by
  have hn0:0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  have hn4:4≤(n:ℝ):=by exact_mod_cast hn
  have hn2:0<(n:ℝ)-2:=by linarith
  have H:=Nat.choose_mul (n:=n) (k:=j) (s:=1) hj
  rw [Nat.choose_one_right,Nat.choose_one_right] at H
  have Hreal:=congrArg (fun k:ℕ=>(k:ℝ)) H
  push_cast at Hreal
  have Hchoose:((n-1).choose (j-1):ℝ)=(n.choose j:ℝ)*(j:ℝ)/(n:ℝ):=by
    apply (eq_div_iff hn0.ne').2
    linarith only [Hreal,show ((n-1).choose (j-1):ℝ)*(n:ℝ)=(n:ℝ)*((n-1).choose (j-1):ℝ) by ring]
  have hchoosele:((n-2).choose (j-1):ℝ)≤((n-1).choose (j-1):ℝ):=by
    have hh: (n-2+1).choose (j-1)=(n-1).choose (j-1):=by rw [show n-2+1=n-1 by omega]
    rw [←hh]
    exact_mod_cast Nat.choose_le_succ (n-2) (j-1)
  have hcast:((n-2:ℕ):ℝ)=(n:ℝ)-2:=Nat.cast_sub (by omega)
  rw [hcast]
  apply (mul_le_mul_of_nonneg_right hchoosele (by positivity)).trans
  rw [Hchoose]
  let e:ℝ:=(n.choose j:ℝ)*(1/(n:ℝ))^j
  have he:0≤e:=by unfold e; positivity
  have heq:(n.choose j:ℝ)*(j:ℝ)/(n:ℝ)*(1/((n:ℝ)-2))^(j-1)=e*(j:ℝ)*((n:ℝ)/((n:ℝ)-2))^(j-1):=by
    unfold e
    rw [show (1/(n:ℝ))^j=(1/(n:ℝ))^(j-1)*(1/(n:ℝ)) by rw [←pow_succ,show j-1+1=j by omega]]
    have hh:(1/(n:ℝ))^(j-1)*((n:ℝ)/((n:ℝ)-2))^(j-1)=(1/((n:ℝ)-2))^(j-1):=by
      rw [←mul_pow]
      congr 1
      field_simp
    rw [←hh]
    ring
  rw [heq]
  have hpow:((n:ℝ)/((n:ℝ)-2))^(j-1)≤Real.exp 3:=by
    have hlog:=Real.log_le_sub_one_of_pos (div_pos hn0 hn2)
    have hrate:Real.log ((n:ℝ)/((n:ℝ)-2))≤2/((n:ℝ)-2):=by
      rw [show (n:ℝ)/((n:ℝ)-2)-1=2/((n:ℝ)-2) by field_simp; ring] at hlog
      exact hlog
    have hcast1:((j-1:ℕ):ℝ)≤(n:ℝ)-1:=by
      have H:(j:ℝ)≤n:=by exact_mod_cast hjn
      have H1:((j-1:ℕ):ℝ)=(j:ℝ)-1:=by exact_mod_cast (Nat.cast_sub hj : ((j-1:ℕ):ℝ)=(j:ℝ)-(1:ℕ))
      rw [H1]
      linarith
    rw [←Real.exp_log (div_pos hn0 hn2),←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hh:=mul_le_mul_of_nonneg_left hrate (Nat.cast_nonneg (j-1))
    have H:=mul_le_mul_of_nonneg_right hcast1 (div_nonneg (by norm_num : 0≤(2:ℝ)) hn2.le)
    have H3:((n:ℝ)-1)*(2/((n:ℝ)-2))≤3:=by
      rw [←mul_div_assoc]
      apply (div_le_iff₀ hn2).2
      linarith
    exact hh.trans (H.trans H3)
  have HH:=mul_le_mul_of_nonneg_left hpow (mul_nonneg he (Nat.cast_nonneg j))
  linarith only [HH,show Real.exp 3*(j:ℝ)*e=e*(j:ℝ)*Real.exp 3 by ring]

end YangEvenCuts
