import YangEvenCuts.SectorColorCount
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n:ℕ}

theorem sectorColor_retention_shape (D:Finset (Fin n)) (X Y Z:Finset (Fin (2*n)))
    (hXY:Disjoint X Y) (hXZ:Disjoint X Z) (hYZ:Disjoint Y Z) (hcover:X∪Y∪Z=Finset.univ)
    (h12:sectorSinglesPlanes X∩sectorSinglesPlanes Y⊆D)
    (s j k l:ℕ) (hYcard:Y.card=2*s)
    (hx:(subsetSingles X).card=2*j) (hy:(subsetSingles Y).card=2*k) (hz:(subsetSingles Z).card=2*l):
    (sectorColorA D Y).card≤s+j ↔ ((sectorSinglesPlanes Y∩sectorSinglesPlanes Z)∩D).card≤l:=by
  let A:=sectorSinglesPlanes X
  let B:=sectorSinglesPlanes Y
  let C:=sectorSinglesPlanes Z
  have h (i:Fin n): (i∈A→i∈B∨i∈C)∧(i∈B→i∈A∨i∈C)∧(i∈C→i∈A∨i∈B)∧¬(i∈A∧i∈B∧i∈C):=
    sectorThree_membership X Y Z hXY hXZ hYZ hcover i
  have he:B∩D=(A∩B)∪((B∩C)∩D):=by
    ext i
    simp only [Finset.mem_union,Finset.mem_inter]
    have H:=h i
    have H':i∈A∧i∈B→i∈D:=fun H=>h12 (Finset.mem_inter.mpr H)
    constructor
    · rintro ⟨hBi,hDi⟩
      rcases H.2.1 hBi with hAi|hCi
      · exact Or.inl ⟨hAi,hBi⟩
      · exact Or.inr ⟨⟨hBi,hCi⟩,hDi⟩
    · rintro (⟨hAi,hBi⟩|⟨⟨hBi,hCi⟩,hDi⟩)
      · exact ⟨hBi,H' ⟨hAi,hBi⟩⟩
      · exact ⟨hBi,hDi⟩
  have hd:Disjoint (A∩B) ((B∩C)∩D):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp (Finset.mem_inter.mp hj).1).2⟩
  have Hd:Disjoint (sectorFullPlanes Y) (B∩D):=(sectorFullSingles_disjoint Y).mono_right Finset.inter_subset_left
  have hC:=sectorThree_counts X Y Z hXY hXZ hYZ hcover j k l hx hy hz
  change (A∩B).card=j+k-l ∧ (A∩C).card=j+l-k ∧ (B∩C).card=k+l-j ∧ _ at hC
  have hcf:=sectorFull_card Y
  rw [hYcard,hy] at hcf
  have HF:(sectorFullPlanes Y).card=s-k:=by omega
  unfold sectorColorA
  change (sectorFullPlanes Y∪(B∩D)).card≤s+j↔((B∩C)∩D).card≤l
  rw [Finset.card_union_of_disjoint Hd,he,Finset.card_union_of_disjoint hd,HF,hC.1]
  omega

theorem sectorColor_retained_count (X Y Z:Finset (Fin (2*n)))
    (hXY:Disjoint X Y) (hXZ:Disjoint X Z) (hYZ:Disjoint Y Z) (hcover:X∪Y∪Z=Finset.univ)
    (s j k l:ℕ) (hYcard:Y.card=2*s)
    (hx:(subsetSingles X).card=2*j) (hy:(subsetSingles Y).card=2*k) (hz:(subsetSingles Z).card=2*l):
    2^n≤2^(2*j+1)*((Finset.univ:Finset (Fin n)).powerset.filter (fun D=>
      sectorSinglesPlanes X∩sectorSinglesPlanes Y⊆D∧
      Disjoint (sectorSinglesPlanes X∩sectorSinglesPlanes Z) D∧
      (sectorColorA D Y).card≤s+j)).card:=by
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
  have H:=sectorRetained_lower (Finset.univ:Finset (Fin n)) (A∩B) (A∩C) (B∩C) l j
    (Finset.subset_univ _) (Finset.subset_univ _) (Finset.subset_univ _) hAB hAC hBC (by omega) (by omega)
  rw [Finset.card_univ,Fintype.card_fin] at H
  have he:sectorRetained (Finset.univ:Finset (Fin n)) (A∩B) (A∩C) (B∩C) l=
      (Finset.univ:Finset (Fin n)).powerset.filter (fun D=>A∩B⊆D∧Disjoint (A∩C) D∧(sectorColorA D Y).card≤s+j):=by
    ext D
    simp only [sectorRetained,Finset.mem_filter]
    constructor
    · rintro ⟨hD,h12,h13,hsize⟩
      exact ⟨hD,h12,h13,(sectorColor_retention_shape D X Y Z hXY hXZ hYZ hcover h12 s j k l hYcard hx hy hz).mpr (by simpa only [Finset.inter_comm D (B∩C)] using hsize)⟩
    · rintro ⟨hD,h12,h13,hsize⟩
      exact ⟨hD,h12,h13,by simpa only [Finset.inter_comm D (B∩C)] using (sectorColor_retention_shape D X Y Z hXY hXZ hYZ hcover h12 s j k l hYcard hx hy hz).mp hsize⟩
  rw [he] at H
  exact H

end YangEvenCuts
