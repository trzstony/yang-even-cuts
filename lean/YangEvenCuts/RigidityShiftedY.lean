import YangEvenCuts.RigidityExtendMaps
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_shifted_factor (r s q k l L:ℕ) (hr:0<r) (hs:0<s) (hq:q≤s)
    (hhalf:s≤2*(s-q)) (hl:0<l) (hk:k≤l+1) (hlk:l≤k+1) (hmin:min k l≤L)
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1) (A:ℝ) (hA:0≤A) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ)):
    Real.sqrt (((r+q:ℕ):ℝ)/((s-q:ℕ):ℝ)*((k:ℝ)+1))≤
      Real.sqrt (6*A)*Real.sqrt (min 1 ((r:ℝ)/(s:ℝ)*(l:ℝ))):=by
  have hsq:0<s-q:=by omega
  have hsqR:0<((s-q:ℕ):ℝ):=by exact_mod_cast hsq
  have hsR:0<(s:ℝ):=by exact_mod_cast hs
  have Hhalf:(s:ℝ)≤2*((s-q:ℕ):ℝ):=by exact_mod_cast hhalf
  have H1:((r+q:ℕ):ℝ)/((s-q:ℕ):ℝ)≤2*A*((r:ℝ)/(s:ℝ)):=by
    apply (div_le_iff₀ hsqR).mpr
    have HH:=mul_le_mul_of_nonneg_left Hhalf (show 0≤A*((r:ℝ)/(s:ℝ)) by positivity)
    have HH':A*((r:ℝ)/(s:ℝ))*(s:ℝ)=A*(r:ℝ):=by field_simp
    rw [HH'] at HH
    exact hrq.trans (HH.trans_eq (by ring))
  have H2:=rigidity_single_shift_factor ((r:ℝ)/(s:ℝ)) (by positivity) k l L hl hk hlk hmin hsat
  have H3:=Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right H1 (show 0≤(k:ℝ)+1 by positivity))
  refine H3.trans ?_
  rw [show 2*A*((r:ℝ)/(s:ℝ))*((k:ℝ)+1)= (2*A)*((r:ℝ)/(s:ℝ)*((k:ℝ)+1)) by ring,Real.sqrt_mul (by positivity :0≤2*A)]
  have H4:=mul_le_mul_of_nonneg_left H2 (Real.sqrt_nonneg (2*A))
  refine H4.trans_eq ?_
  rw [←mul_assoc,←Real.sqrt_mul (by positivity :0≤2*A),show 2*A*3=6*A by ring]

theorem rigidity_cocycle_y (r s t q:ℕ) (hq:q≤s):
    Real.sqrt (yang q r (s-q+t))*Real.sqrt (yang (q+r) (s-q) t)=
      Real.sqrt (yang q (s-q) (r+t))*Real.sqrt (yang r s t):=by
  have H:=rigidity_D_cocycle r q (s-q) t
  rw [yang_swap₁₂ r q (s-q+t),Nat.add_comm r q,Nat.add_sub_of_le hq] at H
  exact H

theorem rigidity_shifted_y_term (r s t q k l L:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t)
    (hl:0<l) (hk:k≤l+1) (hlk:l≤k+1) (hmin:min k l≤L)
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1)
    (Q E y' z:PlaneFock n) (hQ:sectorPairedSupport q Q) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hy:sectorGradeSupport (s-q) y') (hz:sectorGradeSupport (r+s) z)
    (A c h:ℝ) (hA:0≤A) (hc:0≤c) (hh:0≤h) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q E‖≤c*Real.sqrt (yang q r (s-q+t))*h):
    ‖Inner.inner ℂ (rigidityIndex l z) (wedgeFock E (rigidityExtMap Q (Real.sqrt (yang q (s-q) (r+t))) (rigidityIndex k y')))‖/
      Real.sqrt (yang r s t)≤
      Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c*h*
        ‖rigidityIndex k y'‖*(Real.sqrt (min 1 ((r:ℝ)/(s:ℝ)*(l:ℝ)))*‖rigidityIndex l z‖):=by
  let D:=Real.sqrt (yang r s t)
  let D1:=Real.sqrt (yang q r (s-q+t))
  let D2:=Real.sqrt (yang q (s-q) (r+t))
  let D3:=Real.sqrt (yang (q+r) (s-q) t)
  have hd:0<D:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hd1:0<D1:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hd2:0<D2:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hd3:0<D3:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have Hcoc:D1*D3=D2*D:=rigidity_cocycle_y r s t q hq
  have Hgrade:=rigidityWedge_grade q r Q E (sectorPairedSupport_grade q Q hQ) he
  have Hsing:=rigidityIndex_mul q 1 Q E hQ he1
  have Hzg:sectorGradeSupport (q+r+(s-q)) (rigidityIndex l z):=by
    rw [show q+r+(s-q)=r+s by omega]
    exact rigidityIndex_grade (r+s) l z hz
  have Hshift:=rigidity_shift_cost (q+r) (s-q) t 1 k l (by omega) hord (by omega) (by omega) (by decide)
    (wedgeFock Q E) (rigidityIndex k y') (rigidityIndex l z) Hgrade (rigidityIndex_grade (s-q) k y' hy) Hzg
    Hsing (rigidityIndex_singles k y') (rigidityIndex_singles l z)
  simp only [Nat.cast_one,div_one,pow_one] at Hshift
  have Hfactor:=rigidity_shifted_factor r s q k l L hr hs hq hhalf hl hk hlk hmin hsat A hA hrq
  rw [Nat.add_comm r q] at Hfactor
  rw [rigidityExtMap_commute q Q E _ _ hQ,inner_smul_right,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd2.le]
  change D2⁻¹*‖Inner.inner ℂ (rigidityIndex l z) (wedgeFock (wedgeFock Q E) (rigidityIndex k y'))‖/D≤_
  have HD:= (div_le_iff₀ hd3).mp Hshift
  have HH:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left Hfactor (show 0≤Real.sqrt (768*Real.exp 3) by positivity))
    (norm_nonneg (wedgeFock Q E))) (norm_nonneg (rigidityIndex k y'))
  have HH':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right HH (norm_nonneg (rigidityIndex l z))) hd3.le
  have Hdef':=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdef
    (show 0≤Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*Real.sqrt (min 1 ((r:ℝ)/(s:ℝ)*(l:ℝ))) by positivity))
    (norm_nonneg (rigidityIndex k y'))) (norm_nonneg (rigidityIndex l z))
  have Hdef'':=mul_le_mul_of_nonneg_right Hdef' hd3.le
  have Hmain:=HD.trans (HH'.trans (by simpa only [mul_assoc] using Hdef''))
  have Hmain':‖Inner.inner ℂ (rigidityIndex l z) (wedgeFock (wedgeFock Q E) (rigidityIndex k y'))‖≤
      (Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c*h*‖rigidityIndex k y'‖*
        (Real.sqrt (min 1 ((r:ℝ)/(s:ℝ)*(l:ℝ)))*‖rigidityIndex l z‖))*(D1*D3):=by
    refine Hmain.trans_eq ?_
    ring
  rw [Hcoc] at Hmain'
  apply (div_le_iff₀ hd).mpr
  apply (inv_mul_le_iff₀ hd2).mpr
  exact Hmain'.trans_eq (by ring)

end YangEvenCuts
