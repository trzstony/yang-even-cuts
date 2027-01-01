import YangEvenCuts.SectorColorExpansion
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 800000
variable {n:ℕ}
noncomputable def sectorTripleSingles (p:SectorTriple n):SectorTriple n:=
    (subsetSingles p.1,subsetSingles p.2.1,subsetSingles p.2.2)

noncomputable def sectorTripleLabels (D:Finset (Fin n)) (p:SectorTriple n):
    Finset (Fin n)×Finset (Fin n)×Finset (Fin n):=
    (sectorFullPlanes p.1,sectorColorA D p.2.1,sectorColorB D p.2.2)

noncomputable def sectorTripleRestore (L:Finset (Fin n)×Finset (Fin n)×Finset (Fin n))
    (p:SectorTriple n):SectorTriple n:=
    (p.1∪pairCoords L.1,p.2.1∪pairCoords (L.2.1\sectorUsedPlanes p.2.1),
      p.2.2∪pairCoords (Finset.univ\(L.2.2∪sectorUsedPlanes p.2.2)))

theorem sectorTripleRestore_left (D:Finset (Fin n)) (p:SectorTriple n):
    sectorTripleRestore (sectorTripleLabels D p) (sectorTripleSingles p)=p:=by
  unfold sectorTripleRestore sectorTripleLabels sectorTripleSingles
  change (subsetSingles p.1∪pairCoords (sectorFullPlanes p.1),
      subsetSingles p.2.1∪pairCoords (sectorColorA D p.2.1\sectorSinglesPlanes p.2.1),
      subsetSingles p.2.2∪pairCoords (Finset.univ\(sectorColorB D p.2.2∪sectorSinglesPlanes p.2.2)))=p
  rw [sectorColorA_recover,sectorColorB_recover,sectorFull_singles_union,sectorFull_singles_union,sectorFull_singles_union]

theorem sectorTripleSingles_disjoint (p:SectorTriple n) (h:sectorTripleDisjoint p):
    sectorTripleDisjoint (sectorTripleSingles p):=
  ⟨h.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    h.2.1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _),
    h.2.2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)⟩

private theorem sector_complement_logic (X Y Z a b c d e f:Prop)
    (h:X∨Y∨Z) (hd:¬(X∧Y)∧¬(X∧Z)∧¬(Y∧Z))
    (E1:X↔a∨d) (E2:Y↔b∨e) (E3:Z↔c∨f)
    (Hh:¬(a∧d)∧¬(b∧e)∧¬(c∧f)):
    ¬((a∨b)∨c)↔(d∨e)∨f:=by
  constructor
  · intro H
    rcases h with hX|hY|hZ
    · rcases E1.mp hX with ha|hh
      · exact False.elim (H (Or.inl (Or.inl ha)))
      · exact Or.inl (Or.inl hh)
    · rcases E2.mp hY with hb|hh
      · exact False.elim (H (Or.inl (Or.inr hb)))
      · exact Or.inl (Or.inr hh)
    · rcases E3.mp hZ with hc|hh
      · exact False.elim (H (Or.inr hc))
      · exact Or.inr hh
  · rintro ((hd'|he)|hf) ((ha|hb)|hc)
    · exact Hh.1 ⟨ha,hd'⟩
    · exact hd.1 ⟨E1.mpr (Or.inr hd'),E2.mpr (Or.inl hb)⟩
    · exact hd.2.1 ⟨E1.mpr (Or.inr hd'),E3.mpr (Or.inl hc)⟩
    · exact hd.1 ⟨E1.mpr (Or.inl ha),E2.mpr (Or.inr he)⟩
    · exact Hh.2.1 ⟨hb,he⟩
    · exact hd.2.2 ⟨E2.mpr (Or.inr he),E3.mpr (Or.inl hc)⟩
    · exact hd.2.1 ⟨E1.mpr (Or.inl ha),E3.mpr (Or.inr hf)⟩
    · exact hd.2.2 ⟨E2.mpr (Or.inl hb),E3.mpr (Or.inr hf)⟩
    · exact Hh.2.2 ⟨hc,hf⟩
theorem sectorTriple_complement_full (p:SectorTriple n) (h:sectorTripleDisjoint p)
    (hc:sectorTripleUnion p=Finset.univ):
    Finset.univ\sectorTripleUnion (sectorTripleSingles p)=
      pairCoords (sectorFullPlanes p.1∪sectorFullPlanes p.2.1∪sectorFullPlanes p.2.2):=by
  have he := congrArg id hc
  unfold sectorTripleUnion at he ⊢
  unfold sectorTripleSingles
  simp only [id_eq] at he
  rw [pairCoords_union,pairCoords_union]
  have hA:=sectorFull_singles_union p.1
  have hB:=sectorFull_singles_union p.2.1
  have hC:=sectorFull_singles_union p.2.2
  have hD (i:Fin (2*n)):¬(i∈subsetSingles p.1∧i∈pairCoords (sectorFullPlanes p.1)) ∧
      ¬(i∈subsetSingles p.2.1∧i∈pairCoords (sectorFullPlanes p.2.1)) ∧
      ¬(i∈subsetSingles p.2.2∧i∈pairCoords (sectorFullPlanes p.2.2)) :=
    ⟨fun H=>Finset.disjoint_left.mp (sectorFull_disjoint_singles p.1) H.1 H.2,
      fun H=>Finset.disjoint_left.mp (sectorFull_disjoint_singles p.2.1) H.1 H.2,
      fun H=>Finset.disjoint_left.mp (sectorFull_disjoint_singles p.2.2) H.1 H.2⟩
  ext i
  simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union]
  have H: i∈p.1∨i∈p.2.1∨i∈p.2.2:=by
    have H:i∈p.1∪p.2.1∪p.2.2:=he.symm ▸ Finset.mem_univ i
    simpa only [Finset.mem_union,or_assoc] using H
  have hd:¬(i∈p.1∧i∈p.2.1)∧¬(i∈p.1∧i∈p.2.2)∧¬(i∈p.2.1∧i∈p.2.2):=
    ⟨fun H=>Finset.disjoint_left.mp h.1 H.1 H.2,fun H=>Finset.disjoint_left.mp h.2.1 H.1 H.2,fun H=>Finset.disjoint_left.mp h.2.2 H.1 H.2⟩
  have E1:i∈p.1↔i∈subsetSingles p.1∨i∈pairCoords (sectorFullPlanes p.1):=by rw [←Finset.mem_union,hA]
  have E2:i∈p.2.1↔i∈subsetSingles p.2.1∨i∈pairCoords (sectorFullPlanes p.2.1):=by rw [←Finset.mem_union,hB]
  have E3:i∈p.2.2↔i∈subsetSingles p.2.2∨i∈pairCoords (sectorFullPlanes p.2.2):=by rw [←Finset.mem_union,hC]
  have Hh:=hD i
  exact sector_complement_logic _ _ _ _ _ _ _ _ _ H hd E1 E2 E3 Hh

theorem sectorTripleTerm_strip (D:Finset (Fin n)) (u v w:PlaneFock n) (p:SectorTriple n)
    (h:sectorTripleDisjoint p):
    let L:=sectorTripleLabels D p
    sectorTripleTerm (sectorStripX L.1 u) (sectorStripY D L.2.1 v) (sectorStripZ D L.2.2 w) (sectorTripleSingles p)=
      sectorTripleTerm u v w p:=by
  dsimp only
  unfold sectorTripleTerm sectorTripleSign sectorTripleLabels sectorTripleSingles sectorStripX sectorStripY sectorStripZ
  change (shuffleSign (subsetSingles p.1) (subsetSingles p.2.1)*shuffleSign (subsetSingles p.1∪subsetSingles p.2.1) (subsetSingles p.2.2))*_ * _ * _ = _
  rw [←sector_triple_sign_strip p.1 p.2.1 p.2.2 h.1 h.2.1 h.2.2]
  rw [sectorStrip_recovered sectorFullPlanes (fun P _=>P) (fun _=>rfl),
    sectorStrip_recovered (sectorColorA D) (fun P M=>P\sectorUsedPlanes M) (sectorColorA_recover D),
    sectorStrip_recovered (sectorColorB D) (fun P M=>Finset.univ\(P∪sectorUsedPlanes M)) (sectorColorB_recover D)]

end YangEvenCuts
