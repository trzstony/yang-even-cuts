import YangEvenCuts.RigidityHigherPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidity_single_shift_factor (lam:ℝ) (hlam:0≤lam) (k l L:ℕ)
    (hl:0<l) (hk:k≤l+1) (hlk:l≤k+1) (hmin:min k l≤L)
    (hsat:lam*((L:ℝ)+1)≤1):
    Real.sqrt (lam*((k:ℝ)+1))≤Real.sqrt 3*Real.sqrt (min 1 (lam*(l:ℝ))):=by
  have hlL:l≤L+1:=by omega
  have H1:lam*(l:ℝ)≤1:=(mul_le_mul_of_nonneg_left (by exact_mod_cast hlL) hlam).trans hsat
  rw [min_eq_right H1]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num :0≤(3:ℝ)),Real.sq_sqrt (by positivity)]
  have H2:(k:ℝ)+1≤3*(l:ℝ):=by exact_mod_cast (show k+1≤3*l by omega)
  nlinarith only [mul_le_mul_of_nonneg_left H2 hlam]

theorem rigidity_single_y_error (r s t m L:ℕ) (hn:n=r+s+t) (hrs:r≤s) (hst:s≤t) (hs:0<s)
    (hm:r+s< m) (E e z:PlaneFock n) (he:sectorGradeSupport r E) (he1:sectorSinglesDegree 1 E)
    (hee:sectorGradeSupport s e) (hz:sectorGradeSupport (r+s) z)
    (hsat:(r:ℝ)/(s:ℝ)*((L:ℝ)+1)≤1)
    (Δ:ℝ) (hΔ:0≤Δ)
    (H:∑ k∈Finset.range m,min 1 ((r:ℝ)/(s:ℝ)*(k:ℝ))*‖rigidityIndex k z‖^2≤18*Δ):
    ∑ i∈(rigidityLowBand m 1 L).filter (fun i=>0< i.2),
      ‖Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock E (rigidityIndex i.1 e))‖/Real.sqrt (yang r s t)≤
       3*Real.sqrt (2304*Real.exp 3)*‖E‖*‖e‖*Real.sqrt (18*Δ):=by
  let C:=Real.sqrt (768*Real.exp 3)
  let lam:ℝ:=(r:ℝ)/(s:ℝ)
  let S:=(rigidityLowBand m 1 L).filter (fun i=>0< i.2)
  let w:=fun k:ℕ=>min 1 (lam*(k:ℝ))
  let f:=fun k:ℕ=>‖rigidityIndex k e‖
  let g:=fun k:ℕ=>Real.sqrt (w k)*‖rigidityIndex k z‖
  have HF (i:ℕ×ℕ) (hi:i∈S):i.1< m∧i.2< m∧i.1≤ i.2+1∧i.2≤ i.1+1:=by
    have HH:=rigidityLowBand_mem m 1 L i (Finset.mem_filter.mp hi).1
    exact ⟨HH.1,HH.2.1,HH.2.2.1,HH.2.2.2.1⟩
  have Hsum:=rigidity_band_sum m 1 S f g (fun _=>norm_nonneg _) (fun _=>by unfold g; positivity) HF
  have Hf:Real.sqrt (∑ k∈Finset.range m,f k^2)=‖e‖:=by unfold f; rw [rigidityIndex_norm_range s m (by omega) e hee,Real.sqrt_sq (norm_nonneg _)]
  have Hg:Real.sqrt (∑ k∈Finset.range m,g k^2)≤Real.sqrt (18*Δ):=by
    apply Real.sqrt_le_sqrt
    unfold g
    have H1:∀ k,0≤w k:=by intro k; unfold w lam; positivity
    simp only [mul_pow,Real.sq_sqrt (H1 _)]
    exact H
  rw [Hf] at Hsum
  norm_num at Hsum

  change (∑ i∈S,_)≤_
  calc
    _≤∑ i∈S,C*Real.sqrt 3*‖E‖*(f i.1*g i.2):=by
      apply Finset.sum_le_sum
      intro i hi
      have HH:=rigidityLowBand_mem m 1 L i (Finset.mem_filter.mp hi).1
      have hc:=rigidity_shift_cost r s t 1 i.1 i.2 hn hrs hst hs (by decide) E (rigidityIndex i.1 e) (rigidityIndex i.2 z) he
        (rigidityIndex_grade s i.1 e hee) (rigidityIndex_grade (r+s) i.2 z hz)
        he1 (rigidityIndex_singles i.1 e) (rigidityIndex_singles i.2 z)
      have hf:=rigidity_single_shift_factor lam (by unfold lam; positivity) i.1 i.2 L (Finset.mem_filter.mp hi).2 HH.2.2.1 HH.2.2.2.1 HH.2.2.2.2.2 hsat
      simp only [Nat.cast_one,div_one,pow_one] at hc
      have hf':=mul_le_mul_of_nonneg_left hf (show 0≤C by positivity)
      change _≤C*Real.sqrt (lam*((i.1:ℝ)+1))*‖E‖*f i.1*‖rigidityIndex i.2 z‖ at hc
      refine hc.trans ?_
      have HM:=mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf' (norm_nonneg E)) (norm_nonneg (rigidityIndex i.1 e))) (norm_nonneg (rigidityIndex i.2 z))
      exact HM.trans_eq (by unfold f g; ring)
    _=C*Real.sqrt 3*‖E‖*(∑ i∈S,f i.1*g i.2):=by rw [Finset.mul_sum]
    _≤C*Real.sqrt 3*‖E‖*(3*‖e‖*Real.sqrt (18*Δ)):=by
      exact mul_le_mul_of_nonneg_left (Hsum.trans (mul_le_mul_of_nonneg_left Hg (by positivity))) (by positivity)
    _=_:=by unfold C; rw [←Real.sqrt_mul (by positivity :0≤768*Real.exp 3),show 768*Real.exp 3*3=2304*Real.exp 3 by ring]; ring

end YangEvenCuts
