import YangEvenCuts.RigidityShiftedY
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_cocycle_z (r s t q:ℕ) (hq:q≤t) (hqs:q≤s):
    Real.sqrt (yang q r (s-q+t))*Real.sqrt (yang (q+r) s (t-q))=
      Real.sqrt (yang q (r+s) (t-q))*Real.sqrt (yang r s t):=by
  have H:=rigidity_D_cocycle q r s (t-q)
  rw [show s+(t-q)=s-q+t by omega,show q+(t-q)=t by omega,mul_comm (Real.sqrt (yang r s t))] at H
  exact H

theorem rigidity_shifted_z_factor (r s q b:ℕ) (hr:0<r) (hs:0<s) (hb:0<b)
    (hhalf:s≤2*b) (A:ℝ) (hA:0≤A) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ)):
    Real.sqrt (((q+r:ℕ):ℝ)/(b:ℝ)*2)≤Real.sqrt (4*A)*Real.sqrt ((r:ℝ)/(s:ℝ)):=by
  have hsR:0<(s:ℝ):=by exact_mod_cast hs
  have hbR:0<(b:ℝ):=by exact_mod_cast hb
  have Hhalf:(s:ℝ)≤2*(b:ℝ):=by exact_mod_cast hhalf
  have H1:((q+r:ℕ):ℝ)/(b:ℝ)≤2*A*((r:ℝ)/(s:ℝ)):=by
    apply (div_le_iff₀ hbR).mpr
    rw [Nat.add_comm q r]
    have HH:=mul_le_mul_of_nonneg_left Hhalf (show 0≤A*((r:ℝ)/(s:ℝ)) by positivity)
    have HH':A*((r:ℝ)/(s:ℝ))*(s:ℝ)=A*(r:ℝ):=by field_simp
    rw [HH'] at HH
    exact hrq.trans (HH.trans_eq (by ring))
  rw [←Real.sqrt_mul (by positivity :0≤4*A)]
  apply Real.sqrt_le_sqrt
  nlinarith only [H1]

theorem rigidity_shifted_z_volume (r s t q:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hqt:q≤t) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t)
    (u y z':PlaneFock n) (hu:sectorGradeSupport (q+r) u) (hu1:sectorSinglesDegree 1 u)
    (hy:sectorGradeSupport s y) (hy1:sectorSinglesDegree 1 y)
    (hz:sectorGradeSupport (q+r+s) z') (hz0:sectorSinglesDegree 0 z')
    (A:ℝ) (hA:0≤A) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ)):
    ‖Inner.inner ℂ z' (wedgeFock u y)‖/Real.sqrt (yang (q+r) s (t-q))≤
      Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*Real.sqrt ((r:ℝ)/(s:ℝ))*‖u‖*‖y‖*‖z'‖:=by
  by_cases h:s≤t-q
  · have H:=rigidity_shift_cost (q+r) s (t-q) 1 1 0 (by omega) (by omega) h hs (by decide) u y z' hu hy hz hu1 hy1 hz0
    norm_num only [Nat.cast_one,one_add_one_eq_two,div_one,pow_one] at H
    have F:=rigidity_shifted_z_factor r s q s hr hs hs (by omega) A hA hrq
    have HF:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left F (show 0≤Real.sqrt (768*Real.exp 3) by positivity)) (norm_nonneg u)) (norm_nonneg y)) (norm_nonneg z')
    exact H.trans (HF.trans_eq (by ring))
  · have h' : t-q≤s:=by omega
    have hzD:=rigidityDual_grade z' (t-q) (q+r+s) (by omega) hz
    have hyD:=rigidityDual_grade y (q+r+(t-q)) s (by omega) hy
    have H:=rigidity_shift_cost (q+r) (t-q) s 1 0 1 (by omega) (by omega) h' (by omega) (by decide)
      u (rigidityDual z') (rigidityDual y) hu hzD hyD hu1 (rigidityDual_singles z' 0 hz0) (rigidityDual_singles y 1 hy1)
    norm_num only [Nat.cast_zero,Nat.cast_one,zero_add,div_one,pow_one, mul_one] at H
    rw [rigidityInner_volume (q+r+(t-q)) _ _ _ hyD,rigidityDual_involution s y hy,
        ←sector_fullVolume_swap23 u y (rigidityDual z') (sectorGradeSupport_even s y hy),
        ←rigidityInner_volume (q+r+s) _ _ _ hz,rigidityDual_norm,rigidityDual_norm,
        yang_swap₂₃ (q+r) (t-q) s] at H
    have F:=rigidity_shifted_z_factor r s q (t-q) hr hs (by omega) (by omega) A hA hrq
    have F':Real.sqrt (((q+r:ℕ):ℝ)/((t-q:ℕ):ℝ))≤Real.sqrt (4*A)*Real.sqrt ((r:ℝ)/(s:ℝ)):=by
      have Hnn:0≤((q+r:ℕ):ℝ)/((t-q:ℕ):ℝ):=by positivity
      exact (Real.sqrt_le_sqrt (by linarith only [Hnn])).trans F
    refine H.trans ?_
    have HF:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left F' (show 0≤Real.sqrt (768*Real.exp 3) by positivity)) (norm_nonneg u)) (norm_nonneg z')) (norm_nonneg y)
    exact HF.trans_eq (by ring)

theorem rigidity_shifted_z_term (r s t q:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hqt:q≤t) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t)
    (Q E y z':PlaneFock n) (hQ:sectorPairedSupport q Q) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hy:sectorGradeSupport s y) (hy1:sectorSinglesDegree 1 y)
    (hz:sectorGradeSupport (q+r+s) z') (hz0:sectorSinglesDegree 0 z')
    (A c h:ℝ) (hA:0≤A) (hc:0≤c) (hh:0≤h) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q E‖≤c*Real.sqrt (yang q r (s-q+t))*h)
    (Δ:ℝ) (hΔ:0≤Δ) (H:(r:ℝ)/(s:ℝ)*‖y‖^2≤18*Δ) (hz1:‖z'‖≤1):
    ‖Inner.inner ℂ (star (rigidityExtMap Q (Real.sqrt (yang q (r+s) (t-q)))) z') (wedgeFock E y)‖/
      Real.sqrt (yang r s t)≤
      Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c*h*Real.sqrt (18*Δ):=by
  let D:=Real.sqrt (yang r s t)
  let D1:=Real.sqrt (yang q r (s-q+t))
  let D2:=Real.sqrt (yang q (r+s) (t-q))
  let D3:=Real.sqrt (yang (q+r) s (t-q))
  have hd:0<D:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hd2:0<D2:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have hd3:0<D3:=Real.sqrt_pos.2 (yang_pos _ _ _)
  have Hcoc:D1*D3=D2*D:=rigidity_cocycle_z r s t q hqt hq
  have Hshift:=rigidity_shifted_z_volume r s t q hn hr hs hq hqt hhalf hord hst (wedgeFock Q E) y z'
    (rigidityWedge_grade q r Q E (sectorPairedSupport_grade q Q hQ) he) (rigidityIndex_mul q 1 Q E hQ he1)
    hy hy1 hz hz0 A hA hrq
  have Hshift':= (div_le_iff₀ hd3).mp Hshift
  have HY:Real.sqrt ((r:ℝ)/(s:ℝ))*‖y‖≤Real.sqrt (18*Δ):=by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    exact H
  have H1:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdef
      (show 0≤Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*Real.sqrt ((r:ℝ)/(s:ℝ)) by positivity)) (norm_nonneg y)) (norm_nonneg z')
  have H2:=Hshift'.trans (mul_le_mul_of_nonneg_right H1 hd3.le)
  have H3:(Real.sqrt ((r:ℝ)/(s:ℝ))*‖y‖)*‖z'‖≤Real.sqrt (18*Δ):=by
    exact (mul_le_mul_of_nonneg_right HY (norm_nonneg z')).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _) hz1)
  have H4:=mul_le_mul_of_nonneg_left H3 (show 0≤Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c*h*(D1*D3) by unfold D1 D3; positivity)
  have H5:‖Inner.inner ℂ z' (wedgeFock (wedgeFock Q E) y)‖≤
      Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c*h*Real.sqrt (18*Δ)*(D1*D3):=by
    refine H2.trans ?_
    calc
      _= (Real.sqrt (768*Real.exp 3)*Real.sqrt (4*A)*c*h*(D1*D3))*((Real.sqrt ((r:ℝ)/(s:ℝ))*‖y‖)*‖z'‖):=by unfold D1; ring
      _≤_:=H4.trans_eq (by ring)
  rw [Hcoc] at H5
  rw [rigidityExtMap_adj_inner q Q E y z' _ hQ,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hd2.le]
  change D2⁻¹*‖Inner.inner ℂ z' (wedgeFock (wedgeFock Q E) y)‖/D≤_
  apply (div_le_iff₀ hd).mpr
  apply (inv_mul_le_iff₀ hd2).mpr
  exact H5.trans_eq (by ring)

end YangEvenCuts
