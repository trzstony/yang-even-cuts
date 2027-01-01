import YangEvenCuts.SubsetPairLower
import YangEvenCuts.SubsetPairLowerError
import YangEvenCuts.SubsetComplexVariance
import YangEvenCuts.SubsetInclusionBound
import YangEvenCuts.SubsetContractPowerBound
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def subsetComplexPairForm (z:Fin n→ℂ):Form (2*n) 2:=
    ∑ i:Fin n,z i • wedge ((standardFrame (2*n)).vec (evenCoord i)) ((standardFrame (2*n)).vec (oddCoord i))

theorem subsetComplexPairLower_sum (z:Fin n→ℂ):
    twoFormLower (subsetComplexPairForm z)=
      ∑ i:Fin n,star (z i) • physicalOrderedAnn (pairCoords ({i}:Finset (Fin n))).sort:=by
  unfold subsetComplexPairForm
  rw [twoFormLower_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [twoFormLower_smul,
    twoFormLower_wedge,frameAnn_standard,frameAnn_standard,subsetPairCoords_sort]
  simp [physicalOrderedAnn]

theorem subsetComplexPairLower_coeff (t:Fin n→ℝ) (z:Fin n→ℂ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    twoFormLower (subsetComplexPairForm z) x S=
      ∑ i:Fin n,if Disjoint (pairCoords {i}) S then star (z i)*x (pairCoords {i}∪S) else 0:=by
  rw [subsetComplexPairLower_sum z,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,physicalOrderedAnn_delta_coeff]
  split_ifs with h
  · rw [inversePlaneSign {i} S h,one_mul]
  · simp

theorem subsetComplexPairLower_Q_nonpaired (t:Fin n→ℝ) (z:Fin n→ℂ) (j:ℕ) (S:Finset (Fin (2*n)))
    (hS:∀ I:Finset (Fin n),pairCoords I≠S):
    twoFormLower (subsetComplexPairForm z) (subsetQ t j) S=0:=by
  rw [subsetComplexPairLower_coeff t z]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with h
  · have hS':∀ I:Finset (Fin n),pairCoords I≠pairCoords {i}∪S:=by
      intro I he
      apply hS (I\{i})
      rw [subsetPairCoords_sdiff,he,Finset.union_sdiff_cancel_left h]
    rw [subsetQ_nonpaired _ _ _ hS',mul_zero]
  · rfl

theorem subsetComplexPairLower_Q_grade (t:Fin n→ℝ) (z:Fin n→ℂ) (j:ℕ) (S:Finset (Fin (2*n))) (hs:S.card≠2*j):
    twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1)) S=0:=by
  rw [subsetComplexPairLower_coeff t z]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with h
  · rw [subsetQ_grade _ _ _ (by rw [Finset.card_union_of_disjoint h,pairCoords_card,Finset.card_singleton]; omega),mul_zero]
  · rfl

theorem subsetComplexPairLower_Q_at (t:Fin n→ℝ) (z:Fin n→ℂ) (ht:∀ i,0≤t i) (j:ℕ) (I:Finset (Fin n)) (hI:I.card=j)
    (he:0<subsetElem Finset.univ t (j+1)):
    twoFormLower (subsetComplexPairForm z) (subsetQ t (j+1)) (pairCoords I)=
      ((Real.sqrt (subsetElem Finset.univ t (j+1)):ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*(∑ i∈Iᶜ,star (z i)*(Real.sqrt (t i):ℂ)):=by
  rw [subsetComplexPairLower_coeff t z,Finset.mul_sum]
  have hh:(∑ i:Fin n,if Disjoint (pairCoords {i}) (pairCoords I) then
      star (z i)*subsetQ t (j+1) (pairCoords {i}∪pairCoords I) else 0)=
      ∑ i∈Iᶜ,((Real.sqrt (subsetElem Finset.univ t (j+1)):ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*(star (z i)*(Real.sqrt (t i):ℂ)):=by
    simp only [pairCoords_disjoint,Finset.disjoint_singleton_left,←pairCoords_union,Finset.singleton_union]
    rw [←Finset.sum_filter]
    have hC:Finset.univ.filter (fun i:Fin n=>i∉I)=Iᶜ:=by ext i; simp
    rw [hC]
    apply Finset.sum_congr rfl
    intro i hi
    have hni:=Finset.mem_compl.mp hi
    rw [subsetQ_coeff t ht (j+1) he (insert i I) (by rw [Finset.card_insert_of_notMem hni,hI]),Finset.prod_insert hni]
    ring
  exact hh

end YangEvenCuts
