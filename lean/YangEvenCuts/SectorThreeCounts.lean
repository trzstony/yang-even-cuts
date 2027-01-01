import YangEvenCuts.SectorTripleCommonEndpoint
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 600000
variable {n:ℕ}

theorem sectorUsedSingles_iff (S:Finset (Fin (2*n))) (i:Fin n):
    i∈sectorUsedPlanes (subsetSingles S) ↔
      ((coord false i∈S ∧ coord true i∉S)∨(coord true i∈S∧coord false i∉S)):=by
  unfold sectorUsedPlanes
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  change coord false i∈subsetSingles S∨coord true i∈subsetSingles S ↔ _
  simp only [subsetSingles,Finset.mem_filter,subsetMate_coord]
  rfl

theorem sectorThree_props (a b c d e f:Prop)
    (h1:a∨b∨c) (h2:d∨e∨f)
    (h3:¬(a∧b) ∧ ¬(a∧c) ∧ ¬(b∧c))
    (h4:¬(d∧e) ∧ ¬(d∧f) ∧ ¬(e∧f)):
    let X:=(a∧¬d)∨(d∧¬a)
    let Y:=(b∧¬e)∨(e∧¬b)
    let Z:=(c∧¬f)∨(f∧¬c)
    (X→Y∨Z)∧(Y→X∨Z)∧(Z→X∨Y)∧¬(X∧Y∧Z):=by
  classical
  dsimp only
  by_cases ha:a <;> by_cases hb:b <;> by_cases hc:c <;> simp_all <;>
    by_cases hd:d <;> by_cases he:e <;> by_cases hf:f <;> simp_all

theorem sectorThree_membership (A B C:Finset (Fin (2*n))) (hAB:Disjoint A B) (hAC:Disjoint A C)
    (hBC:Disjoint B C) (hcover:A∪B∪C=Finset.univ) (i:Fin n):
    let a:=i∈sectorUsedPlanes (subsetSingles A)
    let b:=i∈sectorUsedPlanes (subsetSingles B)
    let c:=i∈sectorUsedPlanes (subsetSingles C)
    (a→(b∨c)) ∧ (b→(a∨c)) ∧ (c→(a∨b)) ∧ ¬(a∧b∧c):=by
  dsimp only
  simp only [sectorUsedSingles_iff]
  have he:coord false i∈A∨coord false i∈B∨coord false i∈C:=by
    have H:coord false i∈A∪B∪C:=by rw [hcover]; exact Finset.mem_univ _
    simpa only [Finset.mem_union,or_assoc] using H
  have ho:coord true i∈A∨coord true i∈B∨coord true i∈C:=by
    have H:coord true i∈A∪B∪C:=by rw [hcover]; exact Finset.mem_univ _
    simpa only [Finset.mem_union,or_assoc] using H
  have hD (k:Fin (2*n)):¬(k∈A∧k∈B) ∧ ¬(k∈A∧k∈C) ∧ ¬(k∈B∧k∈C):=
    ⟨fun h=>Finset.disjoint_left.mp hAB h.1 h.2,fun h=>Finset.disjoint_left.mp hAC h.1 h.2,fun h=>Finset.disjoint_left.mp hBC h.1 h.2⟩
  have H1:=hD (coord false i)
  have H2:=hD (coord true i)
  exact sectorThree_props _ _ _ _ _ _ he ho H1 H2

theorem sectorThree_count_core {ι:Type*} [DecidableEq ι] (A B C:Finset ι)
    (h:∀ i:ι,(i∈A→i∈B∨i∈C)∧(i∈B→i∈A∨i∈C)∧(i∈C→i∈A∨i∈B)∧¬(i∈A∧i∈B∧i∈C)):
    A.card=(A∩B).card+(A∩C).card ∧
    B.card=(A∩B).card+(B∩C).card ∧
    C.card=(A∩C).card+(B∩C).card:=by
  have hA:(A∩B)∪(A∩C)=A:=by ext i; simp only [Finset.mem_union,Finset.mem_inter]; have H:=h i; tauto
  have hB:(A∩B)∪(B∩C)=B:=by ext i; simp only [Finset.mem_union,Finset.mem_inter]; have H:=h i; tauto
  have hC:(A∩C)∪(B∩C)=C:=by ext i; simp only [Finset.mem_union,Finset.mem_inter]; have H:=h i; tauto
  have d1:Disjoint (A∩B) (A∩C):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp hj).2⟩
  have d2:Disjoint (A∩B) (B∩C):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hi).2,(Finset.mem_inter.mp hj).2⟩
  have d3:Disjoint (A∩C) (B∩C):=by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (h i).2.2.2 ⟨(Finset.mem_inter.mp hi).1,(Finset.mem_inter.mp hj).1,(Finset.mem_inter.mp hi).2⟩
  exact ⟨(congrArg Finset.card hA.symm).trans (Finset.card_union_of_disjoint d1), (congrArg Finset.card hB.symm).trans (Finset.card_union_of_disjoint d2), (congrArg Finset.card hC.symm).trans (Finset.card_union_of_disjoint d3)⟩

theorem sectorThree_counts (A B C:Finset (Fin (2*n))) (hAB:Disjoint A B) (hAC:Disjoint A C)
    (hBC:Disjoint B C) (hcover:A∪B∪C=Finset.univ) (j k l:ℕ)
    (ha:(subsetSingles A).card=2*j) (hb:(subsetSingles B).card=2*k) (hc:(subsetSingles C).card=2*l):
    let X:=sectorUsedPlanes (subsetSingles A)
    let Y:=sectorUsedPlanes (subsetSingles B)
    let Z:=sectorUsedPlanes (subsetSingles C)
    (X∩Y).card=j+k-l ∧ (X∩Z).card=j+l-k ∧ (Y∩Z).card=k+l-j ∧
      j≤k+l ∧ k≤j+l ∧ l≤j+k:=by
  dsimp only
  have H:=sectorThree_count_core (sectorUsedPlanes (subsetSingles A)) (sectorUsedPlanes (subsetSingles B)) (sectorUsedPlanes (subsetSingles C))
    (fun i=>sectorThree_membership A B C hAB hAC hBC hcover i)
  rw [sectorUsed_card _ (sectorSingle_valid A),sectorUsed_card _ (sectorSingle_valid B),sectorUsed_card _ (sectorSingle_valid C),ha,hb,hc] at H
  omega

end YangEvenCuts
