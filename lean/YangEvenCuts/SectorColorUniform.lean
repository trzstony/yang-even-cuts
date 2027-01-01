import YangEvenCuts.SectorColorExact
import YangEvenCuts.SectorColorRetention
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {ι:Type*} [DecidableEq ι]

theorem sectorSmallColors_card (C:Finset ι) (l:ℕ):
    (sectorSmallColors C l).card=∑ i∈Finset.range (l+1),C.card.choose i:=by
  classical
  have H:sectorSmallColors C l=(Finset.range (l+1)).biUnion (fun i=>C.powersetCard i):=by
    ext K
    simp only [sectorSmallColors,Finset.mem_filter,Finset.mem_powerset,Finset.mem_biUnion,Finset.mem_range,Finset.mem_powersetCard]
    constructor
    · rintro ⟨hS,hK⟩
      exact ⟨K.card,by omega,hS,rfl⟩
    · rintro ⟨i,hi,hS,hK⟩
      exact ⟨hS,by omega⟩
  rw [H,Finset.card_biUnion]
  · simp only [Finset.card_powersetCard]
  · intro i hi j hj hne
    exact Finset.disjoint_left.mpr (fun K hK hK' => hne ((Finset.mem_powersetCard.mp hK).2.symm.trans (Finset.mem_powersetCard.mp hK').2))

variable {n:ℕ}
theorem sectorColor_retained_exact (X Y Z:Finset (Fin (2*n)))
    (hXY:Disjoint X Y) (hXZ:Disjoint X Z) (hYZ:Disjoint Y Z) (hcover:X∪Y∪Z=Finset.univ)
    (s j k l:ℕ) (hYcard:Y.card=2*s)
    (hx:(subsetSingles X).card=2*j) (hy:(subsetSingles Y).card=2*k) (hz:(subsetSingles Z).card=2*l):
    ((Finset.univ:Finset (Fin n)).powerset.filter (fun D=>
      sectorSinglesPlanes X∩sectorSinglesPlanes Y⊆D∧
      Disjoint (sectorSinglesPlanes X∩sectorSinglesPlanes Z) D∧
      (sectorColorA D Y).card≤s+j)).card =
      (∑ i∈Finset.range (l+1),(k+l-j).choose i)*2^(n-(j+k+l)):=by
  classical
  let A:=sectorSinglesPlanes X
  let B:=sectorSinglesPlanes Y
  let C:=sectorSinglesPlanes Z
  have h (i:Fin n): (i∈A→i∈B∨i∈C)∧(i∈B→i∈A∨i∈C)∧(i∈C→i∈A∨i∈B)∧¬(i∈A∧i∈B∧i∈C):=
    sectorThree_membership X Y Z hXY hXZ hYZ hcover i
  have hAB:Disjoint (A∩B) (A∩C):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp hj).2⟩
  have hAC:Disjoint (A∩B) (B∩C):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp hj).2⟩
  have hBC:Disjoint (A∩C) (B∩C):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hj).1,(Finset.mem_inter.mp hi).2⟩
  have hC:=sectorThree_counts X Y Z hXY hXZ hYZ hcover j k l hx hy hz
  change (A∩B).card=j+k-l ∧ (A∩C).card=j+l-k ∧ (B∩C).card=k+l-j ∧ _ at hC
  have H:=sectorRetained_exact (Finset.univ:Finset (Fin n)) (A∩B) (A∩C) (B∩C) l
    (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _) hAB hAC hBC
  have he:sectorRetained (Finset.univ:Finset (Fin n)) (A∩B) (A∩C) (B∩C) l=
      (Finset.univ:Finset (Fin n)).powerset.filter (fun D=>A∩B⊆D∧Disjoint (A∩C) D∧(sectorColorA D Y).card≤s+j):=by
    ext D
    simp only [sectorRetained,Finset.mem_filter]
    constructor
    · rintro ⟨hD,h12,h13,hsize⟩
      exact ⟨hD,h12,h13,(sectorColor_retention_shape D X Y Z hXY hXZ hYZ hcover h12 s j k l hYcard hx hy hz).mpr (by simpa only [Finset.inter_comm D (B∩C)] using hsize)⟩
    · rintro ⟨hD,h12,h13,hsize⟩
      exact ⟨hD,h12,h13,by simpa only [Finset.inter_comm D (B∩C)] using (sectorColor_retention_shape D X Y Z hXY hXZ hYZ hcover h12 s j k l hYcard hx hy hz).mp hsize⟩
  rw [he,sectorSmallColors_card,Finset.card_univ,Fintype.card_fin,hC.1,hC.2.1,hC.2.2.1] at H
  change (Finset.univ.powerset.filter _).card=_
  rw [H]
  congr 2
  omega
end YangEvenCuts
