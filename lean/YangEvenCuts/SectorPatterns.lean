import YangEvenCuts.SectorPairedUniform
namespace YangEvenCuts
open scoped BigOperators InnerProductSpace
set_option maxHeartbeats 750000
variable {n:ℕ}

def sectorFullPlanes (S:Finset (Fin (2*n))):Finset (Fin n):=
  Finset.univ.filter (fun i=>evenCoord i∈S ∧ oddCoord i∈S)

def sectorUsedPlanes (M:Finset (Fin (2*n))):Finset (Fin n):=
  Finset.univ.filter (fun i=>evenCoord i∈M ∨ oddCoord i∈M)

def sectorFreePlanes (M:Finset (Fin (2*n))):Finset (Fin n):=
  Finset.univ\sectorUsedPlanes M

theorem sectorSingle_valid (S:Finset (Fin (2*n))) (k:Fin (2*n)) (hk:k∈subsetSingles S):
    subsetMate k∉subsetSingles S:=by
  have H:subsetMate k∉S:=(Finset.mem_filter.mp hk).2
  exact fun h=>H (Finset.mem_filter.mp h).1

theorem sectorFull_mem (S:Finset (Fin (2*n))) (i:Fin n):
    i∈sectorFullPlanes S ↔ coord false i∈S ∧ coord true i∈S:=by
  simp [sectorFullPlanes,coord]

theorem sectorFree_mem (M:Finset (Fin (2*n))) (i:Fin n):
    i∈sectorFreePlanes M ↔ coord false i∉M ∧ coord true i∉M:=by
  simp [sectorFreePlanes,sectorUsedPlanes,coord,not_or]

theorem sectorFull_pair_subset (S:Finset (Fin (2*n))):pairCoords (sectorFullPlanes S)⊆S:=by
  intro k hk
  obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
  have hi: i∈sectorFullPlanes S:=(coord_mem b i _).mp hk
  have H:coord false i∈S ∧ coord true i∈S:=(sectorFull_mem S i).mp hi
  cases b
  · exact H.1
  · exact H.2

theorem sectorFull_disjoint_singles (S:Finset (Fin (2*n))):Disjoint (subsetSingles S) (pairCoords (sectorFullPlanes S)):=by
  apply Finset.disjoint_left.mpr
  intro k hks hkp
  exact (Finset.mem_filter.mp hks).2 (sectorFull_pair_subset S ((subsetMate_mem_pair _ k).2 hkp))

theorem sectorFull_singles_union (S:Finset (Fin (2*n))):
    subsetSingles S∪pairCoords (sectorFullPlanes S)=S:=by
  ext k
  constructor
  · intro h
    rcases Finset.mem_union.mp h with h|h
    · exact (Finset.mem_filter.mp h).1
    · exact sectorFull_pair_subset S h
  · intro hk
    by_cases H:subsetMate k∈S
    · apply Finset.mem_union_right
      obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
      rw [subsetMate_coord] at H
      apply (coord_mem b i _).2
      rw [sectorFull_mem]
      cases b <;> simp_all
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hk,H⟩)

theorem sectorFull_free (S:Finset (Fin (2*n))):
    sectorFullPlanes S⊆sectorFreePlanes (subsetSingles S):=by
  intro i hi
  rw [sectorFull_mem] at hi
  rw [sectorFree_mem]
  constructor <;> intro h
  · exact (Finset.mem_filter.mp h).2 (by rw [subsetMate_coord]; exact hi.2)
  · exact (Finset.mem_filter.mp h).2 (by rw [subsetMate_coord]; exact hi.1)

theorem sectorFull_card (S:Finset (Fin (2*n))):
    S.card=(subsetSingles S).card+2*(sectorFullPlanes S).card:=by
  have H:=Finset.card_union_of_disjoint (sectorFull_disjoint_singles S)
  rw [sectorFull_singles_union,pairCoords_card] at H
  exact H

theorem sectorUsed_card (M:Finset (Fin (2*n))) (hM:∀ k∈M,subsetMate k∉M):
    (sectorUsedPlanes M).card=M.card:=by
  let f:Fin (2*n)→Fin n:=fun k=>((subsetCoordEquiv n).symm k).2
  have he:sectorUsedPlanes M=M.image f:=by
    ext i
    simp only [sectorUsedPlanes,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image]
    constructor
    · rintro (hi|hi)
      · refine ⟨evenCoord i,hi,?_⟩
        change ((subsetCoordEquiv n).symm (coord false i)).2=i
        rw [show coord false i=(subsetCoordEquiv n) (false,i) from rfl,Equiv.symm_apply_apply]
      · refine ⟨oddCoord i,hi,?_⟩
        change ((subsetCoordEquiv n).symm (coord true i)).2=i
        rw [show coord true i=(subsetCoordEquiv n) (true,i) from rfl,Equiv.symm_apply_apply]
    · rintro ⟨k,hk,rfl⟩
      obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
      change evenCoord (((subsetCoordEquiv n).symm (coord b i)).2)∈M ∨ oddCoord (((subsetCoordEquiv n).symm (coord b i)).2)∈M
      rw [show coord b i=(subsetCoordEquiv n) (b,i) from rfl,Equiv.symm_apply_apply]
      cases b
      · exact Or.inl hk
      · exact Or.inr hk
  rw [he,Finset.card_image_of_injOn]
  intro i hi j hj hij
  let a:Bool×Fin n:=(subsetCoordEquiv n).symm i
  let b:Bool×Fin n:=(subsetCoordEquiv n).symm j
  have hij':a.2=b.2:=hij
  by_contra H
  have ha:a.1≠b.1:=fun H1=>H ((subsetCoordEquiv n).symm.injective (Prod.ext H1 hij'))
  have hm:subsetMate i=j:=by
    unfold subsetMate
    have ha':(!a.1)=b.1:=by cases ha₁:a.1 <;> cases hb₁:b.1 <;> simp_all
    change coord (!a.1) a.2=j
    rw [ha',hij']
    exact Equiv.apply_symm_apply (subsetCoordEquiv n) j
  exact hM i hi (hm.symm ▸ hj)

theorem sectorFree_card (M:Finset (Fin (2*n))) (hM:∀ k∈M,subsetMate k∉M):
    (sectorFreePlanes M).card=n-M.card:=by
  unfold sectorFreePlanes
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,sectorUsed_card M hM]

theorem sectorBlock_singles (M:Finset (Fin (2*n))) (K:Finset (Fin n))
    (hM:∀ k∈M,subsetMate k∉M) (hK:K⊆sectorFreePlanes M):
    subsetSingles (M∪pairCoords K)=M:=by
  have hd:Disjoint (pairCoords K) M:=by
    apply Finset.disjoint_left.mpr
    intro k hk hm
    obtain ⟨b,i,rfl⟩:=inverseCoord_surj k
    have hi: i∈K:=(coord_mem b i _).mp hk
    have H:coord false i∉M ∧ coord true i∉M:=(sectorFree_mem M i).mp (hK hi)
    cases b
    · exact H.1 hm
    · exact H.2 hm
  rw [Finset.union_comm,subsetSingles_union_paired K M hd]
  ext k
  simp only [subsetSingles,Finset.mem_filter]
  exact ⟨And.left,fun h=>⟨h,hM k h⟩⟩

theorem sectorBlock_full (M:Finset (Fin (2*n))) (K:Finset (Fin n))
    (hM:∀ k∈M,subsetMate k∉M) (hK:K⊆sectorFreePlanes M):
    sectorFullPlanes (M∪pairCoords K)=K:=by
  ext i
  rw [sectorFull_mem,Finset.mem_union,Finset.mem_union,coord_mem,coord_mem]
  have hm:¬(coord false i∈M∧coord true i∈M):=by
    intro H
    exact hM (coord false i) H.1 (by rw [subsetMate_coord]; exact H.2)
  tauto

end YangEvenCuts
