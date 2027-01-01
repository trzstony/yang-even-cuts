import YangEvenCuts.SectorColorRestore
namespace YangEvenCuts
open scoped BigOperators
set_option maxHeartbeats 900000
variable {n:ℕ}

noncomputable def sectorRetainedVolume (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):ℂ:=
  ∑ p:SectorTriple n,if sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ∧sectorColorOK D p∧
      (sectorColorA D p.2.1).card≤s+j then sectorTripleTerm u v w p else 0

noncomputable def sectorGroupedVolume (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):ℂ:=
  ∑ L:SectorLabels n,if Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.2.1.card≤s+j then
      sectorRestrictedPureVolume D (sectorStripX L.1 u) (sectorStripY D L.2.1 v) (sectorStripZ D L.2.2 w) else 0

noncomputable def sectorRetainedSupport (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):Finset (SectorTriple n):=
  Finset.univ.filter (fun p=>sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ∧sectorColorOK D p∧
    (sectorColorA D p.2.1).card≤s+j∧u p.1≠0∧v p.2.1≠0∧w p.2.2≠0)

noncomputable def sectorGroupedSupport (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):Finset (SectorLabels n×SectorTriple n):=
  Finset.univ.filter (fun a=>let L:=a.1;let p:=a.2
    (Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.2.1.card≤s+j)∧
    (sectorTripleDisjoint p∧sectorColorOK D p)∧
    (sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion p)≠0)∧
    (sectorStripX L.1 u p.1≠0∧sectorStripY D L.2.1 v p.2.1≠0∧sectorStripZ D L.2.2 w p.2.2≠0))

theorem sectorRetainedVolume_support (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):
    sectorRetainedVolume D s j u v w=∑ p∈sectorRetainedSupport D s j u v w,sectorTripleTerm u v w p:=by
  classical
  unfold sectorRetainedVolume sectorRetainedSupport
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases H:sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ∧sectorColorOK D p∧(sectorColorA D p.2.1).card≤s+j
  · rw [if_pos H]
    by_cases hu:u p.1=0 <;> by_cases hv:v p.2.1=0 <;> by_cases hw:w p.2.2=0 <;>
      simp [H.1,H.2.1,H.2.2.1,H.2.2.2,hu,hv,hw,sectorTripleTerm]
  · have H':¬(sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ∧sectorColorOK D p∧
    (sectorColorA D p.2.1).card≤s+j∧u p.1≠0∧v p.2.1≠0∧w p.2.2≠0):=fun HH=>H ⟨HH.1,HH.2.1,HH.2.2.1,HH.2.2.2.1⟩
    rw [if_neg H,if_neg H']

noncomputable def sectorGroupedTerm (D:Finset (Fin n)) (u v w:PlaneFock n) (a:SectorLabels n×SectorTriple n):ℂ:=
  sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion a.2)*
    sectorTripleTerm (sectorStripX a.1.1 u) (sectorStripY D a.1.2.1 v) (sectorStripZ D a.1.2.2 w) a.2

theorem sectorGroupedVolume_support (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):
    sectorGroupedVolume D s j u v w=∑ a∈sectorGroupedSupport D s j u v w,sectorGroupedTerm D u v w a:=by
  classical
  unfold sectorGroupedVolume sectorGroupedSupport
  rw [Finset.sum_filter]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro L hL
  dsimp only
  let H:=Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.2.1.card≤s+j
  by_cases hH:H
  · rw [if_pos hH]
    unfold sectorRestrictedPureVolume
    apply Finset.sum_congr rfl
    intro p hp
    change (if sectorTripleDisjoint p∧sectorColorOK D p then _ else 0)=
      if H∧(sectorTripleDisjoint p∧sectorColorOK D p)∧_ then _ else 0
    by_cases h:sectorTripleDisjoint p∧sectorColorOK D p
    · rw [if_pos h]
      by_cases he:sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion p)=0 <;>
        by_cases hu:sectorStripX L.1 u p.1=0 <;> by_cases hv:sectorStripY D L.2.1 v p.2.1=0 <;>
        by_cases hw:sectorStripZ D L.2.2 w p.2.2=0 <;>
        simp [hH,h,he,hu,hv,hw,sectorGroupedTerm,sectorTripleTerm]
    · rw [if_neg h,if_neg (fun H=>h H.2.1)]
  · rw [if_neg hH]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    exact if_neg (fun H=>hH H.1)

theorem sectorColor_grouped_equality (D:Finset (Fin n)) (s j:ℕ) (u v w:PlaneFock n):
    sectorRetainedVolume D s j u v w=sectorGroupedVolume D s j u v w:=by
  classical
  rw [sectorRetainedVolume_support,sectorGroupedVolume_support]
  let f:=fun p:SectorTriple n=>(sectorTripleLabels D p,sectorTripleSingles p)
  apply Finset.sum_bij (fun p _=>f p)
  · intro p hp
    have H:sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ∧sectorColorOK D p∧
      (sectorColorA D p.2.1).card≤s+j∧u p.1≠0∧v p.2.1≠0∧w p.2.2≠0:=(Finset.mem_filter.mp hp).2
    have hL:=sectorColor_labels D p.1 p.2.1 p.2.2 H.1.1 H.1.2.1 H.1.2.2 H.2.1 H.2.2.1.1 H.2.2.1.2
    have hC:sectorColorOK D (sectorTripleSingles p):=by
      unfold sectorColorOK sectorTripleSingles sectorSinglesPlanes
      rw [sectorPure_singles_self _ (sectorSingle_valid _),sectorPure_singles_self _ (sectorSingle_valid _),sectorPure_singles_self _ (sectorSingle_valid _)]
      exact H.2.2.1
    have hK:=sectorTriple_complement_full p H.1 H.2.1
    have hExp:sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion (sectorTripleSingles p))=1:=by rw [hK,sectorExp_coeff]; simp
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_,?_,?_,?_,?_,?_⟩
    · exact ⟨hL.1,hL.2,H.2.2.2.1⟩
    · exact ⟨sectorTripleSingles_disjoint p H.1,hC⟩
    · change sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion (sectorTripleSingles p))≠0
      rw [hExp]
      norm_num
    · change sectorStripX (sectorFullPlanes p.1) u (subsetSingles p.1)≠0
      unfold sectorStripX
      rw [sectorStrip_recovered _ _ (fun _=>rfl)]
      exact H.2.2.2.2.1
    · change sectorStripY D (sectorColorA D p.2.1) v (subsetSingles p.2.1)≠0
      unfold sectorStripY
      rw [sectorStrip_recovered _ _ (sectorColorA_recover D)]
      exact H.2.2.2.2.2.1
    · change sectorStripZ D (sectorColorB D p.2.2) w (subsetSingles p.2.2)≠0
      unfold sectorStripZ
      rw [sectorStrip_recovered _ _ (sectorColorB_recover D)]
      exact H.2.2.2.2.2.2
  · intro p hp q hq he
    have HH:=congrArg (fun a:SectorLabels n×SectorTriple n=>sectorTripleRestore a.1 a.2) he
    change sectorTripleRestore (sectorTripleLabels D p) (sectorTripleSingles p)=sectorTripleRestore (sectorTripleLabels D q) (sectorTripleSingles q) at HH
    simpa only [sectorTripleRestore_left] using HH
  · intro a ha
    let L:=a.1
    let p:=a.2
    have H:(Disjoint L.1 L.2.1∧L.1∪L.2.1=L.2.2∧L.2.1.card≤s+j)∧
      (sectorTripleDisjoint p∧sectorColorOK D p)∧
      (sectorExp (n:=n) 1 (Finset.univ\sectorTripleUnion p)≠0)∧
      (sectorStripX L.1 u p.1≠0∧sectorStripY D L.2.1 v p.2.1≠0∧sectorStripZ D L.2.2 w p.2.2≠0):=(Finset.mem_filter.mp ha).2
    have hK:∃ K:Finset (Fin n),pairCoords K=Finset.univ\sectorTripleUnion p:=by
      by_contra! hK
      exact H.2.2.1 (sectorExp_zero 1 _ hK)
    obtain ⟨K,hK⟩:=hK
    let q:=sectorTripleRestore L p
    have HR:=sector_restore_labels D L p u v w H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2
    have HP:=sector_restore_partition D L p u v w H.1.1 H.1.2.1 H.2.1.1 H.2.1.2 K hK H.2.2.2.1 H.2.2.2.2.1 H.2.2.2.2.2
    change sectorTripleLabels D q=L∧sectorTripleSingles q=p∧_ at HR
    change sectorTripleDisjoint q∧sectorTripleUnion q=Finset.univ∧sectorColorOK D q at HP
    have hY:sectorColorA D q.2.1=L.2.1:=congrArg (fun L:SectorLabels n=>L.2.1) HR.1
    refine ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,HP.1,HP.2.1,HP.2.2,?_,HR.2.2.1,HR.2.2.2.1,HR.2.2.2.2⟩,Prod.ext HR.1 HR.2.1⟩
    rw [hY]
    exact H.1.2.2
  · intro p hp
    have H:sectorTripleDisjoint p∧sectorTripleUnion p=Finset.univ∧sectorColorOK D p∧
      (sectorColorA D p.2.1).card≤s+j∧u p.1≠0∧v p.2.1≠0∧w p.2.2≠0:=(Finset.mem_filter.mp hp).2
    unfold sectorGroupedTerm f
    rw [sectorTriple_complement_full p H.1 H.2.1,sectorExp_coeff,sectorTripleTerm_strip D u v w p H.1]
    simp

end YangEvenCuts
