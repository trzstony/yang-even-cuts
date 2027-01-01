import YangEvenCuts.SectorColorAverageVolume
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n:ℕ}
abbrev SectorLabels (n:ℕ):=Finset (Fin n)×Finset (Fin n)×Finset (Fin n)

theorem sectorColorA_single (D:Finset (Fin n)) (S:SectorCoord n) (i:Fin n) (hi:i∈sectorSinglesPlanes S):
    i∈sectorColorA D S↔i∈D:=by
  unfold sectorColorA
  simp only [Finset.mem_union,Finset.mem_inter,hi,true_and]
  have H:i∉sectorFullPlanes S:=fun h=>Finset.disjoint_left.mp (sectorFullSingles_disjoint S) h hi
  simp [H]

theorem sectorColorB_single (D:Finset (Fin n)) (S:SectorCoord n) (i:Fin n) (hi:i∈sectorSinglesPlanes S):
    i∈sectorColorB D S↔i∈D:=by
  unfold sectorColorB
  simp [hi]

theorem sectorUsed_complement_paired (p:SectorTriple n) (K:Finset (Fin n))
    (hK:pairCoords K=Finset.univ\sectorTripleUnion p):
    K=Finset.univ\(sectorUsedPlanes p.1∪sectorUsedPlanes p.2.1∪sectorUsedPlanes p.2.2):=by
  ext i
  have h0:=coord_mem false i K
  have h1:=coord_mem true i K
  rw [hK] at h0 h1
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,sectorTripleUnion,Finset.mem_union] at h0 h1
  unfold sectorUsedPlanes
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,Finset.mem_filter]
  change i∈K ↔ ¬(((coord false i∈p.1∨coord true i∈p.1)∨
      (coord false i∈p.2.1∨coord true i∈p.2.1))∨(coord false i∈p.2.2∨coord true i∈p.2.2))
  constructor
  · intro h H
    have H0:=h0.mpr h
    have H1:=h1.mpr h
    rcases H with (HA|HB)|HC
    · exact HA.elim (fun h=>H0 (Or.inl (Or.inl h))) (fun h=>H1 (Or.inl (Or.inl h)))
    · exact HB.elim (fun h=>H0 (Or.inl (Or.inr h))) (fun h=>H1 (Or.inl (Or.inr h)))
    · exact HC.elim (fun h=>H0 (Or.inr h)) (fun h=>H1 (Or.inr h))
  · intro H
    apply h0.mp
    rintro ((h|h)|h)
    · exact H (Or.inl (Or.inl (Or.inl h)))
    · exact H (Or.inl (Or.inr (Or.inl h)))
    · exact H (Or.inr (Or.inl h))

theorem sector_restore_labels (D:Finset (Fin n)) (L:SectorLabels n) (p:SectorTriple n)
    (u v w:PlaneFock n)
    (hu:sectorStripX L.1 u p.1≠0)
    (hv:sectorStripY D L.2.1 v p.2.1≠0)
    (hw:sectorStripZ D L.2.2 w p.2.2≠0):
    let q:=sectorTripleRestore L p
    sectorTripleLabels D q=L∧sectorTripleSingles q=p∧u q.1≠0∧v q.2.1≠0∧w q.2.2≠0:=by
  dsimp only
  have H1:=sectorStrip_valid sectorFullPlanes (fun P _=>P) L.1 u p.1 hu
  have H2:=sectorStrip_valid (sectorColorA D) (fun P M=>P\sectorUsedPlanes M) L.2.1 v p.2.1 hv
  have H3:=sectorStrip_valid (sectorColorB D) (fun P M=>Finset.univ\(P∪sectorUsedPlanes M)) L.2.2 w p.2.2 hw
  dsimp only at H1 H2 H3
  exact ⟨Prod.ext H1.1 (Prod.ext H2.1 H3.1),Prod.ext H1.2.1 (Prod.ext H2.2.1 H3.2.1),H1.2.2,H2.2.2,H3.2.2⟩

theorem sector_restore_partition (D:Finset (Fin n)) (L:SectorLabels n) (p:SectorTriple n)
    (u v w:PlaneFock n)
    (hP:Disjoint L.1 L.2.1) (hB:L.1∪L.2.1=L.2.2)
    (h:sectorTripleDisjoint p) (hC:sectorColorOK D p)
    (K:Finset (Fin n)) (hK:pairCoords K=Finset.univ\sectorTripleUnion p)
    (hu:sectorStripX L.1 u p.1≠0)
    (hv:sectorStripY D L.2.1 v p.2.1≠0)
    (hw:sectorStripZ D L.2.2 w p.2.2≠0):
    let q:=sectorTripleRestore L p
    sectorTripleDisjoint q∧sectorTripleUnion q=Finset.univ∧sectorColorOK D q:=by
  dsimp only
  let q:=sectorTripleRestore L p
  have H:=sector_restore_labels D L p u v w hu hv hw
  change sectorTripleLabels D q=L∧sectorTripleSingles q=p∧_ at H
  have hX:sectorFullPlanes q.1=L.1:=congrArg Prod.fst H.1
  have hY:sectorColorA D q.2.1=L.2.1:=congrArg (fun L:SectorLabels n=>L.2.1) H.1
  have hZ:sectorColorB D q.2.2=L.2.2:=congrArg (fun L:SectorLabels n=>L.2.2) H.1
  have hM:subsetSingles q.1=p.1:=congrArg Prod.fst H.2.1
  have hN:subsetSingles q.2.1=p.2.1:=congrArg (fun p:SectorTriple n=>p.2.1) H.2.1
  have hO:subsetSingles q.2.2=p.2.2:=congrArg (fun p:SectorTriple n=>p.2.2) H.2.1
  have hh1:∀ k∈p.1,subsetMate k∉p.1:=by rw [←hM]; exact sectorSingle_valid _
  have hh2:∀ k∈p.2.1,subsetMate k∉p.2.1:=by rw [←hN]; exact sectorSingle_valid _
  have hh3:∀ k∈p.2.2,subsetMate k∉p.2.2:=by rw [←hO]; exact sectorSingle_valid _
  have e1:=sectorPure_singles_self p.1 hh1
  have e2:=sectorPure_singles_self p.2.1 hh2
  have e3:=sectorPure_singles_self p.2.2 hh3
  have hm:=sectorPure_match p h hh1 hh2 hh3 K hK
  have eM:sectorSinglesPlanes q.1=sectorUsedPlanes p.1:=by unfold sectorSinglesPlanes; rw [hM]
  have eN:sectorSinglesPlanes q.2.1=sectorUsedPlanes p.2.1:=by unfold sectorSinglesPlanes; rw [hN]
  have eO:sectorSinglesPlanes q.2.2=sectorUsedPlanes p.2.2:=by unfold sectorSinglesPlanes; rw [hO]
  unfold sectorSinglesPlanes at hm
  simp only [e1,e2,e3] at hm
  unfold sectorColorOK sectorSinglesPlanes at hC
  simp only [e1,e2,e3] at hC
  have hXP:Disjoint L.1 (sectorUsedPlanes p.1):=by rw [←hX,←eM]; exact sectorFullSingles_disjoint _
  have hYP:∀ i∈sectorUsedPlanes p.2.1,i∈L.2.1↔i∈D:=by
    intro i hi
    rw [←hY]
    exact sectorColorA_single D q.2.1 i (eN.symm ▸ hi)
  have hZP:∀ i∈sectorUsedPlanes p.2.2,i∈L.2.2↔i∈D:=by
    intro i hi
    rw [←hZ]
    exact sectorColorB_single D q.2.2 i (eO.symm ▸ hi)
  have HR:=sector_rebuild_fullsets D L.1 L.2.1 L.2.2 p.1 p.2.1 p.2.2 hP hB hm hXP hYP hZP hC.1 hC.2
  dsimp only at HR
  let F:=L.1
  let G:=L.2.1\sectorUsedPlanes p.2.1
  let J:=Finset.univ\(L.2.2∪sectorUsedPlanes p.2.2)
  change Disjoint F G∧Disjoint F J∧Disjoint G J∧F∪G∪J=_ at HR
  have hUnion:F∪G∪J=K:=HR.2.2.2.trans (sectorUsed_complement_paired p K hK).symm
  have hKp:Disjoint (pairCoords K) (sectorTripleUnion p):=by rw [hK]; exact Finset.disjoint_sdiff.symm
  have hF:pairCoords F⊆pairCoords K:=by
    rw [←hUnion,pairCoords_union,pairCoords_union]
    exact Finset.subset_union_left.trans Finset.subset_union_left
  have hG:pairCoords G⊆pairCoords K:=by
    rw [←hUnion,pairCoords_union,pairCoords_union]
    exact Finset.subset_union_right.trans Finset.subset_union_left
  have hJ:pairCoords J⊆pairCoords K:=by
    rw [←hUnion,pairCoords_union,pairCoords_union]
    exact Finset.subset_union_right
  have hS1:p.1⊆sectorTripleUnion p:=Finset.subset_union_left.trans Finset.subset_union_left
  have hS2:p.2.1⊆sectorTripleUnion p:=Finset.subset_union_right.trans Finset.subset_union_left
  have hS3:p.2.2⊆sectorTripleUnion p:=Finset.subset_union_right
  have hFG:Disjoint (pairCoords F) (pairCoords G):=(pairCoords_disjoint _ _).mpr HR.1
  have hFJ:Disjoint (pairCoords F) (pairCoords J):=(pairCoords_disjoint _ _).mpr HR.2.1
  have hGJ:Disjoint (pairCoords G) (pairCoords J):=(pairCoords_disjoint _ _).mpr HR.2.2.1
  change sectorTripleDisjoint q∧sectorTripleUnion q=Finset.univ∧sectorColorOK D q
  refine ⟨?_,?_,?_⟩
  · change Disjoint (p.1∪pairCoords F) (p.2.1∪pairCoords G)∧
      Disjoint (p.1∪pairCoords F) (p.2.2∪pairCoords J)∧Disjoint (p.2.1∪pairCoords G) (p.2.2∪pairCoords J)
    simp only [Finset.disjoint_union_left,Finset.disjoint_union_right]
    exact ⟨⟨⟨h.1,hKp.mono hF hS2⟩,(hKp.mono hG hS1).symm,hFG⟩,
      ⟨⟨h.2.1,hKp.mono hF hS3⟩,(hKp.mono hJ hS1).symm,hFJ⟩,
      ⟨h.2.2,hKp.mono hG hS3⟩,(hKp.mono hJ hS2).symm,hGJ⟩
  · change (p.1∪pairCoords F)∪(p.2.1∪pairCoords G)∪(p.2.2∪pairCoords J)=Finset.univ
    have he:(p.1∪pairCoords F)∪(p.2.1∪pairCoords G)∪(p.2.2∪pairCoords J)=sectorTripleUnion p∪pairCoords (F∪G∪J):=by
      rw [pairCoords_union,pairCoords_union]
      unfold sectorTripleUnion
      ac_rfl
    rw [he,hUnion,hK]
    exact Finset.union_sdiff_of_subset (Finset.subset_univ _)
  · unfold sectorColorOK
    rw [eM,eN,eO]
    exact hC

end YangEvenCuts
