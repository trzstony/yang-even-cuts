import YangEvenCuts.SubsetNormalizedPower
import YangEvenCuts.InverseLocalOccupancy
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 500000
variable {n:ℕ}

theorem subsetPairCoords_singleton (i:Fin n):pairCoords ({i}:Finset (Fin n))={evenCoord i,oddCoord i}:=by simp [pairCoords]

theorem subsetPairCoords_sort (i:Fin n):(pairCoords ({i}:Finset (Fin n))).sort=[evenCoord i,oddCoord i]:=by
  rw [subsetPairCoords_singleton,Finset.sort_insert]
  · simp
  · intro k hk
    rw [Finset.mem_singleton] at hk
    subst k
    change 2*i.val≤2*i.val+1
    omega
  · simp [even_ne_odd]

theorem subsetPairLower_sum (t:Fin n→ℝ):
    twoFormLower (inversePairForm (fun i=>Real.sqrt (t i)))=
      ∑ i:Fin n,(Real.sqrt (t i):ℂ) • physicalOrderedAnn (pairCoords ({i}:Finset (Fin n))).sort:=by
  unfold inversePairForm
  rw [twoFormLower_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [twoFormLower_smul,show star (Real.sqrt (t i):ℂ)=(Real.sqrt (t i):ℂ) from Complex.conj_ofReal _,
    twoFormLower_wedge,frameAnn_standard,frameAnn_standard,subsetPairCoords_sort]
  simp [physicalOrderedAnn]

theorem subsetPairLower_coeff (t:Fin n→ℝ) (x:PlaneFock n) (S:Finset (Fin (2*n))):
    twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) x S=
      ∑ i:Fin n,if Disjoint (pairCoords {i}) S then (Real.sqrt (t i):ℂ)*x (pairCoords {i}∪S) else 0:=by
  rw [subsetPairLower_sum,LinearMap.sum_apply,WithLp.ofLp_sum,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [LinearMap.smul_apply,PiLp.smul_apply,smul_eq_mul,physicalOrderedAnn_delta_coeff]
  split_ifs with h
  · rw [inversePlaneSign {i} S h,one_mul]
  · simp

theorem subsetPairCoords_sdiff (I J:Finset (Fin n)):
    pairCoords (I\J)=pairCoords I\pairCoords J:=by
  ext k
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  simp only [coord_mem,Finset.mem_sdiff]

theorem subsetPairLower_Q_nonpaired (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n)))
    (hS:∀ I:Finset (Fin n),pairCoords I≠S):
    twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t j) S=0:=by
  rw [subsetPairLower_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with h
  · have hS':∀ I:Finset (Fin n),pairCoords I≠pairCoords {i}∪S:=by
      intro I he
      apply hS (I\{i})
      rw [subsetPairCoords_sdiff,he,Finset.union_sdiff_cancel_left h]
    rw [subsetQ_nonpaired _ _ _ hS',mul_zero]
  · rfl

theorem subsetPairLower_Q_grade (t:Fin n→ℝ) (j:ℕ) (S:Finset (Fin (2*n))) (hs:S.card≠2*j):
    twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1)) S=0:=by
  rw [subsetPairLower_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  split_ifs with h
  · rw [subsetQ_grade _ _ _ (by rw [Finset.card_union_of_disjoint h,pairCoords_card,Finset.card_singleton]; omega),mul_zero]
  · rfl

theorem subsetPairLower_Q_at (t:Fin n→ℝ) (ht:∀ i,0≤t i) (j:ℕ) (I:Finset (Fin n)) (hI:I.card=j)
    (he:0<subsetElem Finset.univ t (j+1)):
    twoFormLower (inversePairForm (fun i=>Real.sqrt (t i))) (subsetQ t (j+1)) (pairCoords I)=
      ((Real.sqrt (subsetElem Finset.univ t (j+1)):ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*(∑ i∈Iᶜ,(t i:ℂ)):=by
  rw [subsetPairLower_coeff,Finset.mul_sum]
  have hh:(∑ i:Fin n,if Disjoint (pairCoords {i}) (pairCoords I) then
      (Real.sqrt (t i):ℂ)*subsetQ t (j+1) (pairCoords {i}∪pairCoords I) else 0)=
      ∑ i∈Iᶜ,((Real.sqrt (subsetElem Finset.univ t (j+1)):ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*(t i:ℂ):=by
    simp only [pairCoords_disjoint,Finset.disjoint_singleton_left,←pairCoords_union,Finset.singleton_union]
    rw [←Finset.sum_filter]
    have hC:Finset.univ.filter (fun i:Fin n=>i∉I)=Iᶜ:=by ext i; simp
    rw [hC]
    apply Finset.sum_congr rfl
    intro i hi
    have hni:=Finset.mem_compl.mp hi
    rw [subsetQ_coeff t ht (j+1) he (insert i I) (by rw [Finset.card_insert_of_notMem hni,hI]),Finset.prod_insert hni]
    have hs:(Real.sqrt (t i):ℂ)^2=(t i:ℂ):=by exact_mod_cast Real.sq_sqrt (ht i)
    linear_combination ((Real.sqrt (subsetElem Finset.univ t (j+1)):ℂ)⁻¹)*(∏ i∈I,(Real.sqrt (t i):ℂ))*hs
  exact hh

end YangEvenCuts
