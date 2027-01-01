import YangEvenCuts.SubsetComplexPairNorm
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

theorem subsetComplexMean_bound (t:Fin n→ℝ) (a:Fin n→ℂ) (j:ℕ) (c:ℝ) (ha:∑ i,a i=0):
    ‖∑ i:Fin n,(subsetInclusion Finset.univ t j {i}:ℂ)*a i‖^2≤
      subsetDeviation Finset.univ c (fun i=>subsetInclusion Finset.univ t j {i})*∑ i,‖a i‖^2:=by
  let p:=fun i:Fin n=>subsetInclusion Finset.univ t j {i}
  have H: (∑ i:Fin n,(p i:ℂ)*a i)=∑ i,((p i-c:ℝ):ℂ)*a i:=by
    push_cast
    simp only [sub_mul,Finset.sum_sub_distrib,←Finset.mul_sum,ha,mul_zero,sub_zero]
  change ‖∑ i:Fin n,(p i:ℂ)*a i‖^2≤_
  rw [H]
  have hn:=norm_sum_le (Finset.univ:Finset (Fin n)) (fun i=>((p i-c:ℝ):ℂ)*a i)
  have hn2:=pow_le_pow_left₀ (norm_nonneg _) hn 2
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs] at hn2
  have hc:=Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ:Finset (Fin n)) (fun i=>|p i-c|) (fun i=>‖a i‖)
  simp only [sq_abs] at hc
  exact hn2.trans hc

theorem subsetComplexVariance_simple (t:Fin n→ℝ) (a:Fin n→ℂ) (j:ℕ)
    (he:0<subsetElem Finset.univ t j) (ht:∀ i,0≤t i):
    subsetComplexVariance Finset.univ t a j≤2*∑ i,‖a i‖^2:=by
  refine (subsetComplexVariance_bound Finset.univ t a j he (fun i _=>ht i)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro i hi
  have hp:=subsetInclusion_bounds Finset.univ t j {i} he (fun i _=>ht i)
  have H:subsetInclusion Finset.univ t j {i}*(1-subsetInclusion Finset.univ t j {i})≤1:=by nlinarith [sq_nonneg (subsetInclusion Finset.univ t j {i})]
  exact (mul_le_mul_of_nonneg_right H (sq_nonneg _)).trans_eq (one_mul _)

theorem subsetComplexSample_norm (t:Fin n→ℝ) (z:Fin n→ℂ) (M:ℝ)
    (ht:∀ i,0≤t i) (hM:∀ i,t i≤M):
    ∑ i,‖star (z i)*(Real.sqrt (t i):ℂ)‖^2≤M*∑ i,‖z i‖^2:=by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [norm_mul,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt (ht i)]
  exact (mul_le_mul_of_nonneg_left (hM i) (sq_nonneg _)).trans_eq (mul_comm _ _)

theorem subsetComplexPairLower_bound (t:Fin n→ℝ) (z:Fin n→ℂ) (M:ℝ)
    (ht:∀ i,0≤t i) (hM:∀ i,t i≤M) (hM0:0≤M) (hsum:∑ i,t i=1)
    (hn:4≤n) (j:ℕ) (hj:1≤j) (hj':j<n) (hj2:3*j≤2*n)
    (he:0<subsetElem Finset.univ t j) (he':0<subsetElem Finset.univ t (j+1))
    (hprev:((n.choose j:ℝ)*(1/(n:ℝ))^j)/2≤subsetElem Finset.univ t j)
    (hnext:((n.choose (j+1):ℝ)*(1/(n:ℝ))^(j+1))/2≤subsetElem Finset.univ t (j+1))
    (hz:∑ i,star (z i)*(Real.sqrt (t i):ℂ)=0) (hZ:∑ i,‖z i‖^2≤1):
    ‖twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1))‖^2≤
      12*((j:ℝ)+1)*M*(2+(2*Real.exp 3*(j:ℝ))^2*subsetDeviation Finset.univ (1/(n:ℝ)) t):=by
  let a:=fun i:Fin n=>star (z i)*(Real.sqrt (t i):ℂ)
  let D:=subsetDeviation Finset.univ (1/(n:ℝ)) t
  let C:ℝ:=(2*Real.exp 3*(j:ℝ))^2*D
  let E:=subsetElem Finset.univ t j
  let F:=subsetElem Finset.univ t (j+1)
  have hz':∑ i,a i=0:=hz
  have hD:0≤D:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hC:0≤C:=by positivity
  have ha:∑ i,‖a i‖^2≤M:=(subsetComplexSample_norm t z M ht hM).trans (mul_le_of_le_one_right hM0 hZ)
  have hv:=subsetComplexVariance_simple t a j he ht
  have hv':subsetComplexVariance Finset.univ t a j≤2*M:=hv.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
  have hd:=subsetInclusion_deviation_bound (Finset.univ:Finset (Fin n)) t j (by simpa using hn) hj (by simpa using hj'.le) (fun i _=>ht i) hsum (by simpa using hprev)
  simp only [Finset.card_univ,Fintype.card_fin] at hd
  change _≤C at hd
  have hm:=subsetComplexMean_bound t a j ((j:ℝ)/(n:ℝ)) hz'
  have hm':‖∑ i:Fin n,(subsetInclusion Finset.univ t j {i}:ℂ)*a i‖^2≤C*M:=by
    exact hm.trans ((mul_le_mul_of_nonneg_right hd (Finset.sum_nonneg fun _ _=>sq_nonneg _)).trans (mul_le_mul_of_nonneg_left ha hC))
  have hs:=subsetComplexSecond_bound t a ht j he
  dsimp only at hs
  have hs':_≤2*M*(2+C):=hs.trans (by nlinarith only [hv',hm'])
  have hr:=subsetElem_neighbor_ratio t ht hsum (by omega) j hj' hj2 hnext
  rw [subsetComplexPairLower_norm t z ht j he he' hz]
  change E/F* _≤12*((j:ℝ)+1)*M*(2+C)
  exact (mul_le_mul_of_nonneg_left hs' (div_nonneg he.le he'.le)).trans
    ((mul_le_mul_of_nonneg_right hr (by positivity :0≤2*M*(2+C))).trans_eq (by ring))
end YangEvenCuts
