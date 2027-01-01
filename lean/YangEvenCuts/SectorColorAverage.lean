import YangEvenCuts.SectorColorReindex
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def sectorColorOK (D:Finset (Fin n)) (p:SectorTriple n):Prop:=
  sectorSinglesPlanes p.1∩sectorSinglesPlanes p.2.1⊆D∧
  Disjoint (sectorSinglesPlanes p.1∩sectorSinglesPlanes p.2.2) D

noncomputable instance (D:Finset (Fin n)) (p:SectorTriple n):Decidable (sectorColorOK D p):=Classical.propDecidable _

theorem sectorPure_singles_self (M:SectorCoord n) (h:∀ k∈M,subsetMate k∉M):subsetSingles M=M:=by
  ext k
  simp only [subsetSingles,Finset.mem_filter]
  exact ⟨And.left,fun hk=>⟨hk,h k hk⟩⟩

theorem sectorPure_match (p:SectorTriple n) (h:sectorTripleDisjoint p)
    (h1:∀ k∈p.1,subsetMate k∉p.1) (h2:∀ k∈p.2.1,subsetMate k∉p.2.1)
    (h3:∀ k∈p.2.2,subsetMate k∉p.2.2)
    (K:Finset (Fin n)) (hK:pairCoords K=Finset.univ\sectorTripleUnion p):
    ∀ i:Fin n,(i∈sectorSinglesPlanes p.1→i∈sectorSinglesPlanes p.2.1∨i∈sectorSinglesPlanes p.2.2)∧
      (i∈sectorSinglesPlanes p.2.1→i∈sectorSinglesPlanes p.1∨i∈sectorSinglesPlanes p.2.2)∧
      (i∈sectorSinglesPlanes p.2.2→i∈sectorSinglesPlanes p.1∨i∈sectorSinglesPlanes p.2.1)∧
      ¬(i∈sectorSinglesPlanes p.1∧i∈sectorSinglesPlanes p.2.1∧i∈sectorSinglesPlanes p.2.2):=by
  have hK1:Disjoint (pairCoords K) p.1:=by rw [hK]; exact Finset.disjoint_sdiff.symm.mono_right (Finset.subset_union_left.trans Finset.subset_union_left)
  have hK2:Disjoint (pairCoords K) p.2.1:=by rw [hK]; exact Finset.disjoint_sdiff.symm.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)
  have hK3:Disjoint (pairCoords K) p.2.2:=by rw [hK]; exact Finset.disjoint_sdiff.symm.mono_right Finset.subset_union_right
  have hcover:(pairCoords K∪p.1)∪p.2.1∪p.2.2=Finset.univ:=by
    rw [Finset.union_assoc,Finset.union_assoc,←Finset.union_assoc p.1,hK]
    unfold sectorTripleUnion
    simp
  have H:=sectorThree_membership (pairCoords K∪p.1) p.2.1 p.2.2
    (Finset.disjoint_union_left.mpr ⟨hK2,h.1⟩)
    (Finset.disjoint_union_left.mpr ⟨hK3,h.2.1⟩) h.2.2 hcover
  intro i
  have HH:=H i
  rw [subsetSingles_union_paired _ _ hK1] at HH
  exact HH

theorem sectorColor_forbidden_empty (D X Y Z:Finset (Fin n)):
    ((X∩Y)\D)∪((X∩Z)∩D)=∅↔X∩Y⊆D∧Disjoint (X∩Z) D:=by
  rw [Finset.union_eq_empty,Finset.sdiff_eq_empty_iff_subset,Finset.disjoint_iff_inter_eq_empty]

noncomputable def sectorColorTwirlVolume (D:Finset (Fin n)) (e:Fin n→Bool) (u v w:PlaneFock n):ℂ:=
  sectorPureVolume (sectorTwirl (fun i=>sectorRoot (e i)) u)
    (sectorTwirl (fun i=>sectorTwirlY (decide (i∈D)) (e i)) v)
    (sectorTwirl (fun i=>sectorTwirlZ (decide (i∈D)) (e i)) w)

theorem sectorColor_pureTerm_average (D:Finset (Fin n)) (u v w:PlaneFock n) (p:SectorTriple n)
    (h:sectorTripleDisjoint p)
    (hm:∀ i:Fin n,(i∈sectorSinglesPlanes p.1→i∈sectorSinglesPlanes p.2.1∨i∈sectorSinglesPlanes p.2.2)∧
      (i∈sectorSinglesPlanes p.2.1→i∈sectorSinglesPlanes p.1∨i∈sectorSinglesPlanes p.2.2)∧
      (i∈sectorSinglesPlanes p.2.2→i∈sectorSinglesPlanes p.1∨i∈sectorSinglesPlanes p.2.1)∧
      ¬(i∈sectorSinglesPlanes p.1∧i∈sectorSinglesPlanes p.2.1∧i∈sectorSinglesPlanes p.2.2)):
    (∑ e:Fin n→Bool,sectorTripleTerm (sectorTwirl (fun i=>sectorRoot (e i)) u)
    (sectorTwirl (fun i=>sectorTwirlY (decide (i∈D)) (e i)) v)
    (sectorTwirl (fun i=>sectorTwirlZ (decide (i∈D)) (e i)) w) p)=
    if sectorColorOK D p then (Fintype.card (Fin n→Bool):ℂ)*sectorTripleTerm u v w p else 0:=by
  classical
  let F:=((sectorSinglesPlanes p.1∩sectorSinglesPlanes p.2.1)\D)∪
      ((sectorSinglesPlanes p.1∩sectorSinglesPlanes p.2.2)∩D)
  have H (e:Fin n→Bool):sectorTripleTerm (sectorTwirl (fun i=>sectorRoot (e i)) u)
    (sectorTwirl (fun i=>sectorTwirlY (decide (i∈D)) (e i)) v)
    (sectorTwirl (fun i=>sectorTwirlZ (decide (i∈D)) (e i)) w) p=
    (∏ i∈F,sectorSign (e i))*sectorTripleTerm u v w p:=by
    unfold sectorTripleTerm
    simp only [sectorTwirl_apply]
    rw [←sectorColor_twirl_factor D (sectorSinglesPlanes p.1) (sectorSinglesPlanes p.2.1) (sectorSinglesPlanes p.2.2) e hm]
    ring
  simp only [H,←Finset.sum_mul,sectorSign_average]
  have he:F=∅↔sectorColorOK D p:=sectorColor_forbidden_empty _ _ _ _
  by_cases hOK:sectorColorOK D p
  · rw [if_pos hOK,if_pos (he.mpr hOK)]
  · rw [if_neg hOK,if_neg (fun H=>hOK (he.mp H)),zero_mul]
end YangEvenCuts
