import YangEvenCuts.SectorPureScalar
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 700000
variable {n:ℕ}

noncomputable def sectorSinglesPlanes (S:Finset (Fin (2*n))):Finset (Fin n):=sectorUsedPlanes (subsetSingles S)

noncomputable def sectorColorA (D:Finset (Fin n)) (S:Finset (Fin (2*n))):Finset (Fin n):=
    sectorFullPlanes S∪(sectorSinglesPlanes S∩D)

noncomputable def sectorColorB (D:Finset (Fin n)) (S:Finset (Fin (2*n))):Finset (Fin n):=
    (Finset.univ\(sectorFullPlanes S∪sectorSinglesPlanes S))∪(sectorSinglesPlanes S∩D)

theorem sectorFullSingles_disjoint (S:Finset (Fin (2*n))):
    Disjoint (sectorFullPlanes S) (sectorSinglesPlanes S):=by
  apply Finset.disjoint_left.mpr
  intro i hf hs
  rw [sectorFull_mem] at hf
  unfold sectorSinglesPlanes at hs
  rw [sectorUsedSingles_iff] at hs
  tauto

theorem sectorColorA_recover (D:Finset (Fin n)) (S:Finset (Fin (2*n))):
    sectorColorA D S\sectorSinglesPlanes S=sectorFullPlanes S:=by
  ext i
  simp only [sectorColorA,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter]
  have H:¬(i∈sectorFullPlanes S∧i∈sectorSinglesPlanes S):=fun h=>Finset.disjoint_left.mp (sectorFullSingles_disjoint S) h.1 h.2
  tauto

theorem sectorColorB_recover (D:Finset (Fin n)) (S:Finset (Fin (2*n))):
    Finset.univ\(sectorColorB D S∪sectorSinglesPlanes S)=sectorFullPlanes S:=by
  ext i
  simp only [sectorColorB,Finset.mem_sdiff,Finset.mem_union,Finset.mem_inter,Finset.mem_univ,true_and]
  have H:¬(i∈sectorFullPlanes S∧i∈sectorSinglesPlanes S):=fun h=>Finset.disjoint_left.mp (sectorFullSingles_disjoint S) h.1 h.2
  tauto

-- Exhaustive local labelled-plane statement, separate from determinant types.
theorem sectorColor_local (a b c d e f color:Prop)
    (h1:a∨b∨c) (h2:d∨e∨f)
    (h3:¬(a∧b) ∧ ¬(a∧c) ∧ ¬(b∧c))
    (h4:¬(d∧e) ∧ ¬(d∧f) ∧ ¬(e∧f)):
    let X:=(a∧¬d)∨(d∧¬a)
    let Y:=(b∧¬e)∨(e∧¬b)
    let Z:=(c∧¬f)∨(f∧¬c)
    let P:=a∧d
    let A:=(b∧e)∨(Y∧color)
    let B:=¬((c∧f)∨Z)∨(Z∧color)
    (X∧Y→color)→(X∧Z→¬color)→¬(P∧A)∧(P∨A↔B):=by
  classical
  dsimp only
  by_cases ha:a <;> by_cases hb:b <;> by_cases hc:c <;> simp_all <;>
    by_cases hd:d <;> by_cases he:e <;> by_cases hf:f <;> simp_all

theorem sectorColor_labels (D:Finset (Fin n)) (X Y Z:Finset (Fin (2*n)))
    (hXY:Disjoint X Y) (hXZ:Disjoint X Z) (hYZ:Disjoint Y Z) (hcover:X∪Y∪Z=Finset.univ)
    (h12:sectorSinglesPlanes X∩sectorSinglesPlanes Y⊆D)
    (h13:Disjoint (sectorSinglesPlanes X∩sectorSinglesPlanes Z) D):
    Disjoint (sectorFullPlanes X) (sectorColorA D Y) ∧
    sectorFullPlanes X∪sectorColorA D Y=sectorColorB D Z:=by
  have H (i:Fin n):¬(i∈sectorFullPlanes X∧i∈sectorColorA D Y)∧
      (i∈sectorFullPlanes X∨i∈sectorColorA D Y↔i∈sectorColorB D Z):=by
    have he:coord false i∈X∨coord false i∈Y∨coord false i∈Z:=by
      have H:coord false i∈X∪Y∪Z:=by rw [hcover]; exact Finset.mem_univ _
      simpa only [Finset.mem_union,or_assoc] using H
    have ho:coord true i∈X∨coord true i∈Y∨coord true i∈Z:=by
      have H:coord true i∈X∪Y∪Z:=by rw [hcover]; exact Finset.mem_univ _
      simpa only [Finset.mem_union,or_assoc] using H
    have hD (k:Fin (2*n)):¬(k∈X∧k∈Y) ∧ ¬(k∈X∧k∈Z) ∧ ¬(k∈Y∧k∈Z):=
      ⟨fun h=>Finset.disjoint_left.mp hXY h.1 h.2,fun h=>Finset.disjoint_left.mp hXZ h.1 h.2,fun h=>Finset.disjoint_left.mp hYZ h.1 h.2⟩
    have h12':i∈sectorSinglesPlanes X∧i∈sectorSinglesPlanes Y→i∈D:=fun H=>h12 (Finset.mem_inter.mpr H)
    have h13':i∈sectorSinglesPlanes X∧i∈sectorSinglesPlanes Z→i∉D:=fun H hD=>Finset.disjoint_left.mp h13 (Finset.mem_inter.mpr H) hD
    unfold sectorSinglesPlanes at h12' h13'
    simp only [sectorUsedSingles_iff] at h12' h13'
    unfold sectorColorA sectorColorB sectorSinglesPlanes
    simp only [Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,sectorFull_mem,sectorUsedSingles_iff]
    exact sectorColor_local _ _ _ _ _ _ _ he ho (hD (coord false i)) (hD (coord true i)) h12' h13'
  refine ⟨Finset.disjoint_left.mpr (fun i hi hj=>(H i).1 ⟨hi,hj⟩),?_⟩
  ext i
  rw [Finset.mem_union,(H i).2]

end YangEvenCuts
