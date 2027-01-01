import YangEvenCuts.SectorThreeCounts
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 650000
variable {n:ℕ}

def sectorSinglesDegree (j:ℕ) (x:PlaneFock n):Prop:=
  ∀ U,x U≠0→(subsetSingles U).card=2*j

theorem sector_fullVolume_partition_nonzero (x y z:PlaneFock n) (h:fullVolume x y z≠0):
    ∃ A B C:Finset (Fin (2*n)),Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
      A∪B∪C=Finset.univ ∧ x A≠0 ∧ y B≠0 ∧ z C≠0:=by
  change wedgeFock (wedgeFock x y) z Finset.univ≠0 at h
  rw [sector_wedgeFock_powerset] at h
  have H:∃ K∈(Finset.univ:Finset (Fin (2*n))).powerset,
      shuffleSign K (Finset.univ\K)*wedgeFock x y K*z (Finset.univ\K)≠0:=by
    by_contra! H
    rw [Finset.sum_eq_zero H] at h
    exact h rfl
  obtain ⟨K,hK,hn⟩:=H
  have hxy:wedgeFock x y K≠0:=fun H=>hn (by simp [H])
  have hz:z (Finset.univ\K)≠0:=fun H=>hn (by simp [H])
  rw [sector_wedgeFock_powerset] at hxy
  have H':∃ A∈K.powerset,shuffleSign A (K\A)*x A*y (K\A)≠0:=by
    by_contra! HH
    rw [Finset.sum_eq_zero HH] at hxy
    exact hxy rfl
  obtain ⟨A,hA,hnA⟩:=H'
  have hx:x A≠0:=fun H=>hnA (by simp [H])
  have hy:y (K\A)≠0:=fun H=>hnA (by simp [H])
  have hAK:A⊆K:=Finset.mem_powerset.mp hA
  refine ⟨A,K\A,Finset.univ\K,Finset.disjoint_sdiff,?_,?_,?_,hx,hy,hz⟩
  · exact Finset.disjoint_sdiff.mono_left hAK
  · exact Finset.disjoint_sdiff.mono_left Finset.sdiff_subset
  · rw [Finset.union_sdiff_of_subset hAK,Finset.union_sdiff_of_subset (Finset.subset_univ _)]

theorem sectorThree_volume_vanish (j k l:ℕ) (x y z:PlaneFock n)
    (hx:sectorSinglesDegree j x) (hy:sectorSinglesDegree k y) (hz:sectorSinglesDegree l z)
    (h:¬(j≤k+l ∧ k≤j+l ∧ l≤j+k)):fullVolume x y z=0:=by
  by_contra hn
  obtain ⟨A,B,C,hAB,hAC,hBC,hcover,hxA,hyB,hzC⟩:=sector_fullVolume_partition_nonzero x y z hn
  have H:=sectorThree_counts A B C hAB hAC hBC hcover j k l (hx A hxA) (hy B hyB) (hz C hzC)
  exact h H.2.2.2

end YangEvenCuts
