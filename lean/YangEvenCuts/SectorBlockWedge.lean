import YangEvenCuts.SectorPatterns
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 800000
variable {n:ℕ}

theorem sector_wedgeFock_powerset (x y:PlaneFock n) (S:Finset (Fin (2*n))) :
    wedgeFock x y S=∑ I∈S.powerset,shuffleSign I (S\I)*x I*y (S\I) := by
  rw [wedgeFock_apply]
  rw [← Finset.sum_filter_add_sum_filter_not (s:=Finset.univ) (p:=fun I=>I⊆S)]
  have he:(∑ I∈Finset.univ.filter (fun I=>¬I⊆S),∑ J:Finset (Fin (2*n)),wedgeKernel I J S*x I*y J)=0:=by
    apply Finset.sum_eq_zero
    intro I hI
    have hn:¬I⊆S:=(Finset.mem_filter.mp hI).2
    apply Finset.sum_eq_zero
    intro J _
    unfold wedgeKernel
    rw [if_neg]
    · ring
    · intro h
      exact hn (by rw [← h.2]; exact Finset.subset_union_left)
  rw [he,add_zero,show Finset.univ.filter (fun I:Finset (Fin (2*n))=>I⊆S)=S.powerset by ext I; simp]
  apply Finset.sum_congr rfl
  intro I hI
  have hs:=Finset.mem_powerset.mp hI
  rw [Finset.sum_eq_single (S\I)]
  · unfold wedgeKernel
    rw [if_pos ⟨Finset.disjoint_sdiff,Finset.union_sdiff_of_subset hs⟩]
  · intro J _ hJ
    unfold wedgeKernel
    rw [if_neg]
    · ring
    · intro h
      apply hJ
      ext j
      simp only [Finset.mem_sdiff]
      have hh:j∈S↔j∈I∨j∈J:=by rw [←h.2,Finset.mem_union]
      have hdd:¬(j∈I∧j∈J):=fun H=>Finset.disjoint_left.mp h.1 H.1 H.2
      tauto
  · simp

theorem sectorBlock_pair_subset (M:Finset (Fin (2*n))) (K I:Finset (Fin n))
    (hM:∀ k∈M,subsetMate k∉M) (hK:K⊆sectorFreePlanes M):
    pairCoords I⊆M∪pairCoords K ↔ I⊆K:=by
  constructor
  · intro h i hi
    have h1:coord false i∈M∪pairCoords K:=h ((coord_mem false i I).mpr hi)
    have h2:coord true i∈M∪pairCoords K:=h ((coord_mem true i I).mpr hi)
    have h3:i∈sectorFullPlanes (M∪pairCoords K):=(sectorFull_mem _ i).mpr ⟨h1,h2⟩
    rwa [sectorBlock_full M K hM hK] at h3
  · intro h k hk
    obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
    exact Finset.mem_union_right _ ((coord_mem b i K).mpr (h ((coord_mem b i I).mp hk)))

theorem sectorBlock_sdiff (M:Finset (Fin (2*n))) (K I:Finset (Fin n))
    (hK:K⊆sectorFreePlanes M) (hI:I⊆K):
    (M∪pairCoords K)\pairCoords I=M∪pairCoords (K\I):=by
  ext k
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  simp only [Finset.mem_sdiff,Finset.mem_union,coord_mem]
  have h: i∈I→coord b i∉M:=by
    intro hi
    have H:coord false i∉M ∧ coord true i∉M:=(sectorFree_mem M i).mp (hK (hI hi))
    cases b
    · exact H.1
    · exact H.2
  tauto

theorem sectorBlock_mul_coeff (r:ℕ) (x y:PlaneFock n) (M:Finset (Fin (2*n))) (K:Finset (Fin n))
    (hx:∀ U,x U≠0→∃ I:Finset (Fin n),I.card=r∧U=pairCoords I)
    (hM:∀ k∈M,subsetMate k∉M) (hK:K⊆sectorFreePlanes M):
    wedgeFock x y (M∪pairCoords K)=
      sectorMul r (fun I=>x (pairCoords I)) (fun J=>y (M∪pairCoords J)) K:=by
  classical
  let S:=M∪pairCoords K
  let A:Finset (Finset (Fin (2*n))):=(K.powersetCard r).image pairCoords
  have ha:A⊆S.powerset:=by
    intro U hU
    obtain ⟨I,hI,rfl⟩:=Finset.mem_image.mp hU
    exact Finset.mem_powerset.mpr ((sectorBlock_pair_subset M K I hM hK).2 (Finset.mem_powersetCard.mp hI).1)
  rw [sector_wedgeFock_powerset]
  change (∑ U∈S.powerset,shuffleSign U (S\U)*x U*y (S\U))=_
  have hsum:(∑ U∈S.powerset,shuffleSign U (S\U)*x U*y (S\U))=
      ∑ U∈A,shuffleSign U (S\U)*x U*y (S\U):=by
    symm
    apply Finset.sum_subset ha
    intro U hU hnot
    have hz:x U=0:=by
      by_contra H
      obtain ⟨I,hI,rfl⟩:=hx U H
      have hi:I⊆K:=(sectorBlock_pair_subset M K I hM hK).1 (Finset.mem_powerset.mp hU)
      exact hnot (Finset.mem_image.mpr ⟨I,Finset.mem_powersetCard.mpr ⟨hi,hI⟩,rfl⟩)
    simp [hz]
  rw [hsum]
  unfold A
  rw [Finset.sum_image (fun I _ J _ h=>pairCoords_injective n h)]
  unfold sectorMul
  apply Finset.sum_congr rfl
  intro I hI
  have hi: I⊆K:=(Finset.mem_powersetCard.mp hI).1
  have hs:shuffleSign (pairCoords I) (S\pairCoords I)=1:=inversePlaneSign _ _ Finset.disjoint_sdiff
  rw [hs,one_mul,sectorBlock_sdiff M K I hK hi]

end YangEvenCuts
