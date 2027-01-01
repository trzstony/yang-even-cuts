import YangEvenCuts.SectorColorStrip
import YangEvenCuts.SectorColorTwirl
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n:ℕ}

theorem sectorRebuild_local (X Y Z P A B color:Prop)
    (h:(X→Y∨Z)∧(Y→X∨Z)∧(Z→X∨Y)∧¬(X∧Y∧Z))
    (hp:¬(P∧A)) (hb:P∨A↔B)
    (hx:X→¬P) (hy:Y→(A↔color)) (hz:Z→(B↔color))
    (h12:X∧Y→color) (h13:X∧Z→¬color):
    let F:=P
    let G:=A∧¬Y
    let H:=¬B∧¬Z
    (¬(F∧G)∧¬(F∧H)∧¬(G∧H))∧
    ((F∨G∨H)↔¬(X∨Y∨Z)):=by
  classical
  dsimp only
  by_cases hX:X <;> by_cases hY:Y <;> by_cases hZ:Z <;> simp_all <;> tauto

theorem sectorStrip_valid (f:SectorLabel n) (g:SectorRecover n) (P:Finset (Fin n)) (x:PlaneFock n)
    (M:Finset (Fin (2*n))) (h:sectorStrip f g P x M≠0):
    let S:=M∪pairCoords (g P M)
    f S=P∧subsetSingles S=M∧x S≠0:=by
  dsimp only
  rw [sectorStrip_apply] at h
  split_ifs at h with H
  · exact ⟨H.1,H.2,h⟩
  · exact False.elim (h rfl)

theorem sectorStripX_size (r j:ℕ) (x:PlaneFock n) (hx:sectorGradeSupport r x) (hj:sectorSinglesDegree j x)
    (P:Finset (Fin n)) (h:sectorStripX P x≠0):P.card=r-j:=by
  classical
  have H:∃ M,sectorStripX P x M≠0:=by
    by_contra! HH
    apply h
    ext M
    exact HH M
  obtain ⟨M,hM⟩:=H
  have hv:=sectorStrip_valid sectorFullPlanes (fun P _=>P) P x M hM
  dsimp only at hv
  have hcard:=sectorFull_card (M∪pairCoords P)
  rw [hx _ hv.2.2,hj _ hv.2.2,hv.1] at hcard
  omega

theorem sectorStripX_pure (j:ℕ) (x:PlaneFock n) (hx:sectorSinglesDegree j x) (P:Finset (Fin n)):
    sectorPure j (sectorStripX P x):=sectorStrip_pure _ _ _ _ _ hx

theorem sectorStripY_pure (j:ℕ) (x:PlaneFock n) (hx:sectorSinglesDegree j x) (D P:Finset (Fin n)):
    sectorPure j (sectorStripY D P x):=sectorStrip_pure _ _ _ _ _ hx

theorem sectorStripZ_pure (j:ℕ) (x:PlaneFock n) (hx:sectorSinglesDegree j x) (D P:Finset (Fin n)):
    sectorPure j (sectorStripZ D P x):=sectorStrip_pure _ _ _ _ _ hx

theorem sector_rebuild_fullsets (D P A B:Finset (Fin n)) (X Y Z:Finset (Fin (2*n)))
    (hP:Disjoint P A) (hB:P∪A=B)
    (h:∀ i:Fin n,(i∈sectorUsedPlanes X→i∈sectorUsedPlanes Y∨i∈sectorUsedPlanes Z)∧
      (i∈sectorUsedPlanes Y→i∈sectorUsedPlanes X∨i∈sectorUsedPlanes Z)∧
      (i∈sectorUsedPlanes Z→i∈sectorUsedPlanes X∨i∈sectorUsedPlanes Y)∧
      ¬(i∈sectorUsedPlanes X∧i∈sectorUsedPlanes Y∧i∈sectorUsedPlanes Z))
    (hx:Disjoint P (sectorUsedPlanes X))
    (hy:∀ i∈sectorUsedPlanes Y,i∈A↔i∈D)
    (hz:∀ i∈sectorUsedPlanes Z,i∈B↔i∈D)
    (h12:sectorUsedPlanes X∩sectorUsedPlanes Y⊆D)
    (h13:Disjoint (sectorUsedPlanes X∩sectorUsedPlanes Z) D):
    let F:=P
    let G:=A\sectorUsedPlanes Y
    let H:=Finset.univ\(B∪sectorUsedPlanes Z)
    Disjoint F G∧Disjoint F H∧Disjoint G H∧
    F∪G∪H=Finset.univ\(sectorUsedPlanes X∪sectorUsedPlanes Y∪sectorUsedPlanes Z):=by
  dsimp only
  have L (i:Fin n):let F:=i∈P;let G:=i∈A∧i∉sectorUsedPlanes Y;let H:=i∉B∧i∉sectorUsedPlanes Z
      (¬(F∧G)∧¬(F∧H)∧¬(G∧H))∧((F∨G∨H)↔¬(i∈sectorUsedPlanes X∨i∈sectorUsedPlanes Y∨i∈sectorUsedPlanes Z)):=by
    apply sectorRebuild_local _ _ _ _ _ _ _ (h i)
    · exact fun H=>Finset.disjoint_left.mp hP H.1 H.2
    · rw [←hB,Finset.mem_union]
    · exact fun H H'=>Finset.disjoint_left.mp hx H' H
    · exact hy i
    · exact hz i
    · exact fun H=>h12 (Finset.mem_inter.mpr H)
    · exact fun H H'=>Finset.disjoint_left.mp h13 (Finset.mem_inter.mpr H) H'
  refine ⟨Finset.disjoint_left.mpr (fun i hi hj=>(L i).1.1 ⟨hi,Finset.mem_sdiff.mp hj⟩),?_,?_,?_⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have H:= (Finset.mem_sdiff.mp hj).2
    exact (L i).1.2.1 ⟨hi,fun h=>H (Finset.mem_union_left _ h),fun h=>H (Finset.mem_union_right _ h)⟩
  · apply Finset.disjoint_left.mpr
    intro i hi hj
    have H:= (Finset.mem_sdiff.mp hj).2
    exact (L i).1.2.2 ⟨Finset.mem_sdiff.mp hi,fun h=>H (Finset.mem_union_left _ h),fun h=>H (Finset.mem_union_right _ h)⟩
  · ext i
    simp only [Finset.mem_union,Finset.mem_sdiff,Finset.mem_univ,true_and,not_or,or_assoc]
    exact (L i).2.trans (by tauto)

end YangEvenCuts
