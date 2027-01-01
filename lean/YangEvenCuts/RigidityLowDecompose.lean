import YangEvenCuts.RigidityHigherPhysical
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 900000
variable {n:ℕ}

theorem rigidityInner_index_expand (r s m:ℕ) (hm:r+s<m) (u y z:PlaneFock n)
    (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z):
    Inner.inner ℂ z (wedgeFock u y)=
      ∑ i∈(Finset.range m)×ˢ(Finset.range m),Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock u (rigidityIndex i.1 y)):=by
  conv_lhs=>rw [←rigidityIndex_sum_range s m (by omega) y hy,←rigidityIndex_sum_range (r+s) m hm z hz]
  change Inner.inner ℂ _ ((wedgeFockRight u) _) = _
  rw [map_sum,sum_inner]
  simp only [inner_sum,Finset.sum_product]
  exact Finset.sum_comm

theorem rigidityInner_tail_expand (r s m L:ℕ) (hm:r+s<m) (u y z:PlaneFock n)
    (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z):
    Inner.inner ℂ (rigidityTail L z) (wedgeFock u (rigidityTail L y))=
      ∑ i∈((Finset.range m).filter (fun k=>L<k))×ˢ((Finset.range m).filter (fun k=>L<k)),
        Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock u (rigidityIndex i.1 y)):=by
  rw [rigidityTail_sum s m L (by omega) y hy,rigidityTail_sum (r+s) m L hm z hz]
  change Inner.inner ℂ _ ((wedgeFockRight u) _) = _
  rw [map_sum,sum_inner]
  simp only [inner_sum,Finset.sum_product]
  exact Finset.sum_comm

theorem rigidityInner_low_decompose (r s m j L:ℕ) (hm:r+s<m) (u y z:PlaneFock n)
    (hu:sectorGradeSupport r u) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hs:sectorSinglesDegree j u):
    Inner.inner ℂ z (wedgeFock u y)=Inner.inner ℂ (rigidityTail L z) (wedgeFock u (rigidityTail L y))+
      ∑ i∈rigidityLowBand m j L,Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock u (rigidityIndex i.1 y)):=by
  classical
  let S:Finset (ℕ×ℕ):=(Finset.range m)×ˢ(Finset.range m)
  let F:ℕ×ℕ→ℂ:=fun i=>Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock u (rigidityIndex i.1 y))
  let T:=S.filter (fun i=>L < i.1∧L < i.2)
  let U:=S.filter (fun i=>¬(L < i.1∧L < i.2))
  have HT:T=((Finset.range m).filter (fun k=>L<k))×ˢ((Finset.range m).filter (fun k=>L<k)):=by
    ext i
    simp only [T,S,Finset.mem_filter,Finset.mem_product]
    tauto
  rw [rigidityInner_index_expand r s m hm u y z hy hz,rigidityInner_tail_expand r s m L hm u y z hy hz,←HT]
  change (∑ i∈S,F i)=(∑ i∈T,F i)+(∑ i∈rigidityLowBand m j L,F i)
  have Hpart:(∑ i∈T,F i)+(∑ i∈U,F i)=∑ i∈S,F i:=Finset.sum_filter_add_sum_filter_not S _ F
  rw [←Hpart]
  congr 1
  symm
  apply Finset.sum_subset
  · intro i hi
    have Hi:=rigidityLowBand_mem m j L i hi
    simp only [U,S,Finset.mem_filter,Finset.mem_product,Finset.mem_range]
    exact ⟨⟨Hi.1,Hi.2.1⟩,by omega⟩
  · intro i hi hnot
    by_contra H
    have HC:=rigidity_shift_nonzero r s j i.1 i.2 u (rigidityIndex i.1 y) (rigidityIndex i.2 z) hu
      (rigidityIndex_grade s i.1 y hy) (rigidityIndex_grade (r+s) i.2 z hz) hs
      (rigidityIndex_singles i.1 y) (rigidityIndex_singles i.2 z) H
    have Hi:=Finset.mem_filter.mp hi
    apply hnot
    apply Finset.mem_filter.mpr
    exact ⟨Hi.1,by omega,by omega,HC.1,by omega⟩

theorem rigidityIndex_off_zero (r:ℕ) (E:PlaneFock n) (he:sectorGradeSupport r E)
    (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0):rigidityIndex 0 E=0:=by
  ext S
  by_contra H
  obtain ⟨I,_,rfl⟩:=rigidityPaired_support r E he S H
  rw [rigidityIndex_apply,hoff] at H
  simp at H

theorem rigidityInner_total_decompose (r s m L:ℕ) (hm:r+s<m) (E y z:PlaneFock n)
    (he:sectorGradeSupport r E) (hy:sectorGradeSupport s y) (hz:sectorGradeSupport (r+s) z)
    (hoff:∀ I:Finset (Fin n),E (pairCoords I)=0):
    Inner.inner ℂ z (wedgeFock E y)=Inner.inner ℂ (rigidityTail L z) (wedgeFock E (rigidityTail L y))+
      ∑ j∈Finset.range r,∑ i∈rigidityLowBand m (j+1) L,
        Inner.inner ℂ (rigidityIndex i.2 z) (wedgeFock (rigidityIndex (j+1) E) (rigidityIndex i.1 y)):=by
  have HEs:∑ j∈Finset.range r,rigidityIndex (j+1) E=E:=by
    have H:=rigidityIndex_sum r E he
    rw [Finset.sum_range_succ',rigidityIndex_off_zero r E he hoff,add_zero] at H
    exact H
  conv_lhs=>rw [←HEs]
  change Inner.inner ℂ z ((wedgeFockLeft y) _) = _
  rw [map_sum,inner_sum]
  change (∑ j∈Finset.range r,Inner.inner ℂ z (wedgeFock (rigidityIndex (j+1) E) y))=_
  simp_rw [rigidityInner_low_decompose r s m _ L hm _ y z (rigidityIndex_grade r _ E he) hy hz (rigidityIndex_singles _ E)]
  rw [Finset.sum_add_distrib]
  congr 1
  conv_rhs=>rw [←HEs]
  change _=Inner.inner ℂ (rigidityTail L z) ((wedgeFockLeft (rigidityTail L y)) _)
  rw [map_sum,inner_sum]
  rfl

end YangEvenCuts
