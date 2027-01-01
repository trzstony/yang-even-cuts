import YangEvenCuts.RigidityShiftedY
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_deflate_B_rate (n r K:ℕ) (hn:6≤n) (hr:0<r)
    (hq:((K*r:ℕ):ℝ)≤((n-2:ℕ):ℝ)-1):
    stringB (n-2) (r-1) (K*r)≤3/((K:ℝ)+1):=by
  have H:=stringB_exp_bound (n-2) (r-1) (K*r) (by omega)
  have hd:0<((n-2:ℕ):ℝ)-1:=by
    have H':(2:ℝ)≤((n-2:ℕ):ℝ):=by exact_mod_cast (show 2≤n-2 by omega)
    linarith
  have hE:Real.exp (((K*r:ℕ):ℝ)/(((n-2:ℕ):ℝ)-1))≤3:=by
    have H1:=Real.exp_le_exp.mpr ((div_le_one hd).mpr hq)
    linarith [Real.exp_one_lt_d9]
  have hrat:((r-1:ℕ):ℝ)/(((r-1:ℕ):ℝ)+((K*r:ℕ):ℝ))≤1/((K:ℝ)+1):=by
    by_cases h:r-1+K*r=0
    · have h0:r-1=0:=by omega
      rw [h0,Nat.cast_zero,zero_div]
      positivity
    · have hd':0<((r-1:ℕ):ℝ)+((K*r:ℕ):ℝ):=by exact_mod_cast (show 0<r-1+K*r by omega)
      apply (div_le_div_iff₀ hd' (by positivity)).mpr
      push_cast
      have hh:((r-1:ℕ):ℝ)≤(r:ℝ):=by exact_mod_cast Nat.sub_le r 1
      nlinarith only [mul_le_mul_of_nonneg_left hh (show 0≤(K:ℝ) by positivity)]
  refine H.trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul hE hrat (by positivity) (by norm_num) |>.trans_eq (by ring)

theorem rigidity_deflate_numeric (r K b:ℕ) (hr:0<r) (hb:0<b)
    (α B ε:ℝ) (hα:0≤α) (hα1:α≤1) (hB:0≤B) (hB1:B≤3/((K:ℝ)+1))
    (hε:0≤ε) (hε1:ε≤1/2) (hεK:ε≤1/((K:ℝ)+1)):
    (1+α)*((r:ℝ)*(b:ℝ)/((((K*r:ℕ):ℝ)+(r:ℝ))*(((K*r:ℕ):ℝ)+(b:ℝ))))*
      ((B+ε)/(1-ε)^2)≤(6/((K:ℝ)+1))^2:=by
  have hrR:0<(r:ℝ):=by exact_mod_cast hr
  have hbR:0<(b:ℝ):=by exact_mod_cast hb
  have H1:(r:ℝ)/(((K*r:ℕ):ℝ)+(r:ℝ))=1/((K:ℝ)+1):=by
    push_cast
    field_simp
    <;> ring
  have H2:(b:ℝ)/(((K*r:ℕ):ℝ)+(b:ℝ))≤1:=by apply (div_le_one (by positivity)).mpr; linarith [show 0≤((K*r:ℕ):ℝ) by positivity]
  have Hrat:(r:ℝ)*(b:ℝ)/((((K*r:ℕ):ℝ)+(r:ℝ))*(((K*r:ℕ):ℝ)+(b:ℝ)))≤1/((K:ℝ)+1):=by
    rw [←div_mul_div_comm,H1]
    exact mul_le_of_le_one_right (by positivity) H2
  have Hden:(1/4:ℝ)≤(1-ε)^2:=by nlinarith [sq_nonneg (1/2-ε)]
  have Hdenp:0<(1-ε)^2:=by linarith
  have Hbe:B+ε≤4/((K:ℝ)+1):=by
    rw [show (4:ℝ)=3+1 by norm_num,add_div]
    exact add_le_add hB1 hεK
  have H3:(B+ε)/(1-ε)^2≤16/((K:ℝ)+1):=by
    calc
      _≤(4/((K:ℝ)+1))/(1-ε)^2:=div_le_div_of_nonneg_right Hbe (by positivity)
      _≤(4/((K:ℝ)+1))/(1/4):=div_le_div_of_nonneg_left (by positivity) (by norm_num) Hden
      _=_:=by ring
  have H4:=mul_le_mul (show 1+α≤2 by linarith) Hrat (by positivity) (by norm_num :0≤(2:ℝ))
  have H5:=mul_le_mul H4 H3 (by positivity) (by positivity)
  refine H5.trans ?_
  calc
    _=32/((K:ℝ)+1)^2:=by field_simp <;> ring
    _≤_:=by rw [div_pow]; exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem rigidity_deflate_rate (r s t K:ℕ) (hn:n=r+s+t) (hn6:6≤n) (hr:0<r) (hK:0<K)
    (hq:K*r≤s) (hqt:0<s-K*r+t)
    (hqn:((K*r:ℕ):ℝ)≤((n-2:ℕ):ℝ)-1)
    (w:Fin n→ℝ) (hw:∀ i,0≤w i) (hws:∑ i,w i=1)
    (E:PlaneFock n) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (htan:∀ u:Form (2*n) 2,Inner.inner ℂ (wedgeFock (subsetPowerF (inversePairForm (fun i=>Real.sqrt (w i))) (r-1)) (gradeEmbed u)) E=0)
    (d:ℝ) (hd:d=Real.sqrt (subsetDeviation Finset.univ (1/(n:ℝ)) w)) (hdsmall:d≤1/8)
    (hkδ:4*((K*r:ℕ):ℝ)*d≤1)
    (ε:ℝ) (hε:0≤ε) (hε1:ε≤1/2) (hεK:ε≤1/((K:ℝ)+1))
    (hsmall:32*Real.exp 2*((r-1+K*r:ℕ):ℝ)^2*d^2≤ε)
    (hα:8*Real.exp 1*((K*r:ℕ):ℝ)*d+68*Real.exp 2*((K*r:ℕ):ℝ)^2*d^2≤1):
    ‖wedgeFock (subsetQ w (K*r)) E‖≤(6/((K:ℝ)+1))*Real.sqrt (yang (K*r) r (s-K*r+t))*‖E‖:=by
  let q:=K*r
  let b:=s-q+t
  let α:=8*Real.exp 1*(q:ℝ)*d+68*Real.exp 2*(q:ℝ)^2*d^2
  have hq0:0<q:=Nat.mul_pos hK hr
  have hb:0<b:=hqt
  have hE:sectorGradeSupport (r-1+1) E:=by rwa [Nat.sub_add_cancel (by omega)]
  have H:=stringDeflate_endpoint n (r-1) q (b-1) (by omega) hn6 w hw hws E hE he1 htan (by omega) d hd hdsmall hkδ ε hε hε1 hsmall
  dsimp only at H
  have hd0:0≤d:=by rw [hd]; positivity
  have hN:(2:ℝ)≤((n-2:ℕ):ℝ):=by exact_mod_cast (show 2≤n-2 by omega)
  have hN0:0≤((n-2:ℕ):ℝ)-1:=by linarith
  have hB:0≤stringB (n-2) (r-1) q:=by unfold stringB; positivity
  have Hnum:=rigidity_deflate_numeric r K b hr hb α (stringB (n-2) (r-1) q) ε (by unfold α; positivity) hα hB (rigidity_deflate_B_rate n r K hn6 hr hqn) hε hε1 hεK
  have Hcast1:((r-1:ℕ):ℝ)+1=(r:ℝ):=by exact_mod_cast Nat.sub_add_cancel (show 1≤r by omega)
  have Hcast2:((b-1:ℕ):ℝ)+1=(b:ℝ):=by exact_mod_cast Nat.sub_add_cancel (show 1≤b by omega)
  have Hcast3:(q:ℝ)+((r-1:ℕ):ℝ)+1=(q:ℝ)+(r:ℝ):=by linarith
  have Hcast4:(q:ℝ)+((b-1:ℕ):ℝ)+1=(q:ℝ)+(b:ℝ):=by linarith
  rw [Hcast3,Hcast4,Hcast1,Hcast2,Nat.sub_add_cancel (show 1≤r by omega),Nat.sub_add_cancel (show 1≤b by omega)] at H
  change _≤(1+α)*_ *yang q r b*_*_ at H
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (yang_pos _ _ _).le]
  have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right Hnum (yang_pos q r b).le) (sq_nonneg ‖E‖)
  refine H.trans ?_
  exact (le_of_eq (by ring)).trans HH

end YangEvenCuts
