import YangEvenCuts.RigidityShiftedY
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_shifted_y_sum (r s t q m L:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t) (hm:r+s< m)
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1)
    (Q E y' z:PlaneFock n) (hQ:sectorPairedSupport q Q) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hy:sectorGradeSupport (s-q) y') (hz:sectorGradeSupport (r+s) z) (hy1:‖y'‖=1)
    (A c h:ℝ) (hA:0≤A) (hc:0≤c) (hh:0≤h) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q E‖≤c*Real.sqrt (yang q r (s-q+t))*h)
    (Δ:ℝ) (H:∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*‖rigidityIndex k z‖^2≤18*Δ):
    ∑ i∈(rigidityLowBand m 1 L).filter (fun i=>0< i.2),
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock E (rigidityExtMap Q (Real.sqrt (yang q (s-q) (r+t))) (rigidityIndex i.1 y')))‖/Real.sqrt (yang r s t)≤
      3*Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c*h*Real.sqrt (18*Δ):=by
  let S:=(rigidityLowBand m 1 L).filter (fun i=>0< i.2)
  let f:=fun k:ℕ=>‖rigidityIndex k y'‖
  let w:=fun k:ℕ=>min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))
  let g:=fun k:ℕ=>Real.sqrt (w k)*‖rigidityIndex k z‖
  let B:=Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c*h
  have HF (i:ℕ×ℕ) (hi:i∈S):i.1< m∧i.2< m∧i.1≤ i.2+1∧i.2≤ i.1+1:=by
    have HH:=rigidityLowBand_mem m 1 L i (Finset.mem_filter.mp hi).1
    exact ⟨HH.1,HH.2.1,HH.2.2.1,HH.2.2.2.1⟩
  have Hsum:=rigidity_band_sum m 1 S f g (fun _=>norm_nonneg _) (fun _=>by unfold g; positivity) HF
  have Hf:Real.sqrt (∑ k∈Finset.range m,f k^2)=1:=by unfold f; rw [rigidityIndex_norm_range (s-q) m (by omega) y' hy,hy1]; norm_num
  have Hg:Real.sqrt (∑ k∈Finset.range m,g k^2)≤Real.sqrt (18*Δ):=by
    apply Real.sqrt_le_sqrt
    unfold g
    have H1:∀ k,0≤w k:=by intro k; unfold w; positivity
    simp only [mul_pow,Real.sq_sqrt (H1 _)]
    exact H
  rw [Hf] at Hsum
  norm_num at Hsum
  change (∑ i∈S,_)≤_
  calc
    _≤∑ i∈S,B*(f i.1*g i.2):=by
      apply Finset.sum_le_sum
      intro i hi
      have HH:=rigidityLowBand_mem m 1 L i (Finset.mem_filter.mp hi).1
      have HT:=rigidity_shifted_y_term r s t q i.1 i.2 L hn hr hs hq hhalf hord hst (Finset.mem_filter.mp hi).2
        HH.2.2.1 HH.2.2.2.1 HH.2.2.2.2.2 hsat Q E y' z hQ he he1 hy hz A c h hA hc hh hrq hdef
      exact HT.trans_eq (by unfold B f g; ring)
    _=B*(∑ i∈S,f i.1*g i.2):=by rw [Finset.mul_sum]
    _≤B*(3*Real.sqrt (18*Δ)):=mul_le_mul_of_nonneg_left (Hsum.trans (mul_le_mul_of_nonneg_left Hg (by norm_num))) (by unfold B; positivity)
    _=_:=by unfold B; ring

theorem rigidity_single_positive_l (r s t q m L:ℕ) (hn:n=r+s+t) (hr:0<r) (hs:0<s)
    (hq:q≤s) (hhalf:s≤2*(s-q)) (hord:q+r≤s-q) (hst:s≤t) (hm:r+s< m)
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1)
    (Q E y y' z:PlaneFock n) (hQ:sectorPairedSupport q Q) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hy:sectorGradeSupport s y) (hy':sectorGradeSupport (s-q) y') (hz:sectorGradeSupport (r+s) z) (hy1:‖y'‖=1)
    (A c h err:ℝ) (hA:0≤A) (hc:0≤c) (hh:0≤h) (hrq:((r+q:ℕ):ℝ)≤A*(r:ℝ))
    (hdef:‖wedgeFock Q E‖≤c*Real.sqrt (yang q r (s-q+t))*h)
    (hE:‖E‖≤h) (herr:‖y-rigidityExtMap Q (Real.sqrt (yang q (s-q) (r+t))) y'‖≤err)
    (Δ:ℝ) (hΔ:0≤Δ) (H:∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*‖rigidityIndex k z‖^2≤18*Δ):
    ∑ i∈(rigidityLowBand m 1 L).filter (fun i=>0< i.2),
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock E (rigidityIndex i.1 y))‖/Real.sqrt (yang r s t)≤
      (3*Real.sqrt (768*Real.exp 3)*Real.sqrt (6*A)*c+
        3*Real.sqrt (2304*Real.exp 3)*err)*h*Real.sqrt (18*Δ):=by
  let T:=rigidityExtMap Q (Real.sqrt (yang q (s-q) (r+t)))
  let e:=y-T y'
  let S:=(rigidityLowBand m 1 L).filter (fun i=>0< i.2)
  have hee:sectorGradeSupport s e:=by
    apply rigidityGrade_sub s y (T y') hy
    rw [show s=q+(s-q) by omega]
    exact rigidityExtMap_grade q (s-q) Q y' _ hQ hy'
  have HS:=rigidity_shifted_y_sum r s t q m L hn hr hs hq hhalf hord hst hm hsat Q E y' z hQ he he1 hy' hz hy1 A c h hA hc hh hrq hdef Δ H
  have HE:=rigidity_single_y_error r s t m L hn (by omega) hst hs hm E e z he he1 hee hz hsat Δ hΔ H
  have Hnorm:∀ k,rigidityIndex k y=rigidityIndex k e+T (rigidityIndex k y'):=by
    intro k
    unfold e T
    rw [rigidityIndex_sub,rigidityExtMap_index q k Q y' _ hQ]
    abel
  have hd:=Real.sqrt_pos.2 (yang_pos r s t)
  change (∑ i∈S,_)≤_
  calc
    _≤∑ i∈S,(‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock E (rigidityIndex i.1 e))‖/Real.sqrt (yang r s t)+
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock E (T (rigidityIndex i.1 y')))‖/Real.sqrt (yang r s t)):=by
      apply Finset.sum_le_sum
      intro i hi
      rw [Hnorm,show wedgeFock E (rigidityIndex i.1 e+T (rigidityIndex i.1 y'))=
        wedgeFock E (rigidityIndex i.1 e)+wedgeFock E (T (rigidityIndex i.1 y')) from (wedgeFockRight E).map_add _ _,
        inner_add_right,←add_div]
      exact div_le_div_of_nonneg_right (norm_add_le _ _) hd.le
    _≤_:=by
      rw [Finset.sum_add_distrib]
      have HE':=mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul_of_nonneg_left hE (show 0≤3*Real.sqrt (2304*Real.exp 3) by positivity)) herr (norm_nonneg e) (by positivity))
        (Real.sqrt_nonneg (18*Δ))
      have HF:=add_le_add (HE.trans HE') HS
      refine HF.trans_eq ?_
      ring

end YangEvenCuts
